#!/usr/bin/env python3
"""
Self-Contained Exact Block-SDP Driver, 80-Digit mpmath Polisher,
and Exact Rational / Quadratic-Field LDL^T Certificate Generator.

Enforces Apple M4 concurrency budget (<= 2 threads) and 100% exact symbolic
verification (zero floating-point trust in certificates).
"""

import os

# Enforce strict <= 2 thread budget before importing numpy/scipy
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "2")
os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")

import json
import math
import struct
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Tuple, Any

import mpmath as mp
import sympy as sp

SDP_IPM_BIN = Path(__file__).resolve().parent / "sdp_ipm"
MODP_INDEP_BIN = Path(__file__).resolve().parent / "modp_indep"
MODP_GRAM_INV_BIN = Path(__file__).resolve().parent / "modp_gram_inv"


def frac_to_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else str(f.numerator)


def str_to_frac(s: Any) -> Fraction:
    if isinstance(s, Fraction):
        return s
    if isinstance(s, int):
        return Fraction(s, 1)
    return Fraction(str(s))


@dataclass
class PSDBlockSpec:
    """
    Symmetric PSD block B^{(l)}(z) = C_0 + sum_{s} z_s C_s >= 0 of size dim x dim,
    with exact rational upper-triangular entries:
      const_entries: dict[(i, j)] -> Fraction  (0 <= i <= j < dim)
      var_entries:   dict[var_idx, dict[(i, j), Fraction]]
    Optional congruence_diag: list of sympy expressions sigma_i (e.g. 1 or sqrt(m))
    if an unscaled orthonormal basis representation Z_unscaled = D_sigma^{-1} Z D_sigma^{-1}
    is also desired for reporting.
    """
    name: str
    dim: int
    const_entries: Dict[Tuple[int, int], Fraction] = field(default_factory=dict)
    var_entries: Dict[int, Dict[Tuple[int, int], Fraction]] = field(default_factory=dict)
    clean_diag: Optional[List[Fraction]] = None

    def add_const(self, i: int, j: int, val: Fraction) -> None:
        if val == 0:
            return
        if i > j:
            i, j = j, i
        cur = self.const_entries.get((i, j), Fraction(0)) + val
        if cur == 0:
            self.const_entries.pop((i, j), None)
        else:
            self.const_entries[(i, j)] = cur

    def add_var(self, var_idx: int, i: int, j: int, val: Fraction) -> None:
        if val == 0:
            return
        if i > j:
            i, j = j, i
        d = self.var_entries.setdefault(var_idx, {})
        cur = d.get((i, j), Fraction(0)) + val
        if cur == 0:
            d.pop((i, j), None)
            if not d:
                self.var_entries.pop(var_idx, None)
        else:
            d[(i, j)] = cur


class ExactBlockSDP:
    """
    Exact rational block-diagonal SDP feasibility problem:
      Find z in R^{num_vars} such that:
        1) sum_s E_{k, s} z_s = f_k                  for k = 0..num_eq-1
        2) C^{(l)}_0 + sum_s z_s C^{(l)}_s >= 0      for l = 0..L-1
      (Scalar linear inequalities g_0 + sum_s g_s z_s >= 0 are 1x1 PSD blocks.)
    """

    def __init__(self, problem_name: str, metadata: Optional[Dict[str, Any]] = None):
        self.problem_name = problem_name
        self.metadata = metadata or {}
        self.var_names: List[str] = []
        self.var_index: Dict[str, int] = {}
        self.equalities: List[Tuple[str, Dict[int, Fraction], Fraction]] = []
        self.blocks: List[PSDBlockSpec] = []

    def add_var(self, name: str) -> int:
        if name in self.var_index:
            return self.var_index[name]
        idx = len(self.var_names)
        self.var_names.append(name)
        self.var_index[name] = idx
        return idx

    def add_equality(self, name: str, coeffs: Dict[int, Fraction], rhs: Fraction) -> None:
        clean = {k: Fraction(v) for k, v in coeffs.items() if v != 0}
        self.equalities.append((name, clean, Fraction(rhs)))

    def add_inequality(self, name: str, coeffs: Dict[int, Fraction], const_term: Fraction = Fraction(0)) -> PSDBlockSpec:
        """Adds sum_s coeffs[s] * z_s + const_term >= 0 as a 1x1 PSD block."""
        blk = PSDBlockSpec(name=name, dim=1)
        blk.add_const(0, 0, Fraction(const_term))
        for s, v in coeffs.items():
            blk.add_var(s, 0, 0, Fraction(v))
        self.blocks.append(blk)
        return blk

    def add_block(self, name: str, dim: int) -> PSDBlockSpec:
        blk = PSDBlockSpec(name=name, dim=dim)
        self.blocks.append(blk)
        return blk


def exact_rref_dict_rows(
    rows: List[Tuple[Dict[int, Fraction], Fraction]],
    num_cols: int,
    track_comb: bool = False,
    col_order: Optional[List[int]] = None,
) -> Tuple[bool, List[int], Dict[int, Tuple[Fraction, Dict[int, Fraction]]], Optional[List[Fraction]]]:
    """
    Exact sparse rational Gauss-Jordan elimination on E z = f.
    Tracks row combinations ONLY when track_comb=True.
    Optional col_order specifies pivot candidate search order (e.g. sparsest columns first).

    Returns:
      (consistent, pivot_cols, pivot_exprs, farkas_witness)
      where if consistent:
        for each pcol in pivot_cols, pivot_exprs[pcol] = (const_val, {free_col: coeff})
        meaning z[pcol] = const_val + sum_{fcol} coeff * z[fcol].
      if inconsistent:
        farkas_witness is u in Q^{num_rows} such that u^T E = 0 and u^T f = -1.
    """
    num_rows = len(rows)
    # Work with sparse dict rows + sparse row-combination tracker
    mat_rows: List[Dict[int, Fraction]] = [dict(r[0]) for r in rows]
    rhs_vals: List[Fraction] = [Fraction(r[1]) for r in rows]
    comb_rows: List[Dict[int, Fraction]] = (
        [{i: Fraction(1)} for i in range(num_rows)] if track_comb else []
    )

    pivot_cols: List[int] = []
    pivot_row_for_col: Dict[int, int] = {}
    cur_row = 0

    cols_iter = col_order if col_order is not None else range(num_cols)
    for col in cols_iter:
        # Pick sparsest pivot row >= cur_row containing col
        best_r = -1
        best_len = 10**9
        for r in range(cur_row, num_rows):
            if col in mat_rows[r]:
                if len(mat_rows[r]) < best_len:
                    best_len = len(mat_rows[r])
                    best_r = r
        if best_r == -1:
            continue

        if best_r != cur_row:
            mat_rows[cur_row], mat_rows[best_r] = mat_rows[best_r], mat_rows[cur_row]
            rhs_vals[cur_row], rhs_vals[best_r] = rhs_vals[best_r], rhs_vals[cur_row]
            if track_comb:
                comb_rows[cur_row], comb_rows[best_r] = comb_rows[best_r], comb_rows[cur_row]

        piv_val = mat_rows[cur_row][col]
        if piv_val != 1:
            inv_piv = Fraction(1, 1) / piv_val
            mat_rows[cur_row] = {c: v * inv_piv for c, v in mat_rows[cur_row].items()}
            rhs_vals[cur_row] *= inv_piv
            if track_comb:
                comb_rows[cur_row] = {i: v * inv_piv for i, v in comb_rows[cur_row].items()}

        piv_dict = mat_rows[cur_row]
        piv_rhs = rhs_vals[cur_row]
        piv_comb = comb_rows[cur_row] if track_comb else {}

        for r in range(num_rows):
            if r == cur_row or col not in mat_rows[r]:
                continue
            factor = mat_rows[r].pop(col)
            target = mat_rows[r]
            for c, pv in piv_dict.items():
                if c == col:
                    continue
                nv = target.get(c, Fraction(0)) - factor * pv
                if nv == 0:
                    target.pop(c, None)
                else:
                    target[c] = nv
            if piv_rhs != 0:
                rhs_vals[r] -= factor * piv_rhs

            if track_comb:
                tcomb = comb_rows[r]
                for idx_orig, cv in piv_comb.items():
                    nv = tcomb.get(idx_orig, Fraction(0)) - factor * cv
                    if nv == 0:
                        tcomb.pop(idx_orig, None)
                    else:
                        tcomb[idx_orig] = nv

        pivot_cols.append(col)
        pivot_row_for_col[col] = cur_row
        cur_row += 1
        if cur_row == num_rows:
            break

    # Check consistency of remaining zero rows
    for r in range(cur_row, num_rows):
        if not mat_rows[r] and rhs_vals[r] != 0:
            if track_comb:
                scale = Fraction(-1, 1) / rhs_vals[r]
                u = [Fraction(0)] * num_rows
                for idx_orig, cv in comb_rows[r].items():
                    u[idx_orig] = cv * scale
                return False, [], {}, u
            return False, [], {}, None

    pivot_exprs: Dict[int, Tuple[Fraction, Dict[int, Fraction]]] = {}
    for pcol in pivot_cols:
        r = pivot_row_for_col[pcol]
        # pcol + sum_{fcol} mat_rows[r][fcol] * z[fcol] = rhs_vals[r]
        free_map = {c: -v for c, v in mat_rows[r].items() if c != pcol}
        pivot_exprs[pcol] = (rhs_vals[r], free_map)

    return True, pivot_cols, pivot_exprs, None


@dataclass
class ReducedBlockMeta:
    orig_block_idx: int
    orig_dim: int
    kept_indices: List[int]
    scale_factor: Fraction  # positive dyadic 2^{-e} applied to reduced block


@dataclass
class ReducedLMI:
    """
    Equality-eliminated, zero-row-trimmed, dyadic-equilibrated LMI:
      B^{(l)}(x) = A^{(l)}_0 + sum_{r=0}^{m-1} x_r A^{(l)}_{r+1} >= 0
    with exact affine map z = z0 + N * x.
    """
    sdp: ExactBlockSDP
    m: int
    z0: List[Fraction]
    # N_cols[r] is sparse dict {orig_var_s: Fraction} for free basis vector r = 0..m-1
    N_cols: List[Dict[int, Fraction]]
    pivot_cols: List[int]
    free_cols: List[int]
    # Active reduced blocks (dim >= 1) and exact embedding metadata back to sdp.blocks
    blocks: List[PSDBlockSpec]
    block_meta: List[ReducedBlockMeta]


def reduce_sdp_exact(sdp: ExactBlockSDP) -> Tuple[bool, Optional[ReducedLMI], Optional[List[Fraction]]]:
    """
    Eliminate E z = f in exact rational arithmetic (preferring sparsest-block-occurrence
    variables as pivots to avoid dense block fill-in!), trim zero rows/cols, equilibrate
    by exact powers of 2, and drop any redundant free directions in ker(A) via Mersenne
    prime P = 2^61 - 1.
    """
    M = len(sdp.var_names)
    eq_rows = [(coeffs, rhs) for (_, coeffs, rhs) in sdp.equalities]

    # Order columns by fewest occurrences across PSD blocks so eliminated pivots stay sparse!
    var_blk_nnz = [0] * M
    for blk in sdp.blocks:
        for s, vent in blk.var_entries.items():
            var_blk_nnz[s] += len(vent)
    col_order = sorted(range(M), key=lambda s: (var_blk_nnz[s], s))

    consistent, pivot_cols, pivot_exprs, farkas_u = exact_rref_dict_rows(
        eq_rows, M, track_comb=True, col_order=col_order
    )
    if not consistent:
        return False, None, farkas_u

    piv_set = set(pivot_cols)
    raw_free_cols = [c for c in range(M) if c not in piv_set]
    free_r_of_s = [-1] * M
    for r_idx, fcol in enumerate(raw_free_cols):
        free_r_of_s[fcol] = r_idx

    # Particular solution z0 (with all free cols = 0)
    z0 = [Fraction(0)] * M
    for pcol in pivot_cols:
        z0[pcol] = pivot_exprs[pcol][0]

    # Basis vectors N_raw[j] and sparse pivot-dependency map
    N_raw: List[Dict[int, Fraction]] = [{fcol: Fraction(1)} for fcol in raw_free_cols]
    fcol_to_r = {fcol: r_idx for r_idx, fcol in enumerate(raw_free_cols)}
    piv_with_deps: List[Tuple[int, List[Tuple[int, Fraction]]]] = []
    for pcol in pivot_cols:
        deps: List[Tuple[int, Fraction]] = []
        for fcol, coeff in pivot_exprs[pcol][1].items():
            if coeff != 0:
                r_idx = fcol_to_r[fcol]
                N_raw[r_idx][pcol] = coeff
                deps.append((r_idx, coeff))
        if deps:
            piv_with_deps.append((pcol, deps))
    piv_deps_map = {pcol: deps for pcol, deps in piv_with_deps}

    # Fast single-pass substitution per block:
    # 99%+ of s are free_r_of_s[s] >= 0 (weight 1, direct shallow dict copy without Fraction mul!),
    # and only piv_with_deps entries fan out into free coordinates.
    raw_blocks: List[PSDBlockSpec] = []
    raw_meta: List[ReducedBlockMeta] = []
    for orig_idx, blk in enumerate(sdp.blocks):
        if blk.dim <= 0:
            continue
        const_map: Dict[Tuple[int, int], Fraction] = dict(blk.const_entries)
        vmap: Dict[int, Dict[Tuple[int, int], Fraction]] = {}
        blk_vars = blk.var_entries

        # Pass 1: shallow-copy all free variables first (each r_free is unique, zero collisions)
        for s, entries in blk_vars.items():
            r_free = free_r_of_s[s]
            if r_free >= 0:
                vmap[r_free] = dict(entries)

        # Pass 2: substitute pivot variables into const_map and accumulate into vmap
        for s, entries in blk_vars.items():
            if free_r_of_s[s] >= 0:
                continue
            z0_s = z0[s]
            if z0_s != 0:
                for pos, v in entries.items():
                    nv = const_map.get(pos, Fraction(0)) + z0_s * v
                    if nv == 0:
                        const_map.pop(pos, None)
                    else:
                        const_map[pos] = nv
            deps = piv_deps_map.get(s)
            if deps:
                for pos, v in entries.items():
                    for r_idx, ns in deps:
                        td = vmap.get(r_idx)
                        if td is None:
                            vmap[r_idx] = {pos: ns * v}
                        else:
                            nv = td.get(pos, Fraction(0)) + ns * v
                            if nv == 0:
                                td.pop(pos, None)
                            else:
                                td[pos] = nv

        # Clean empty var dicts & detect active rows/cols and max_abs in one scan
        active_rc = set()
        max_abs = 0.0
        empty_r = []
        for pos, v in const_map.items():
            active_rc.add(pos[0])
            active_rc.add(pos[1])
            av = abs(float(v))
            if av > max_abs:
                max_abs = av
        for r_idx, vent in vmap.items():
            if not vent:
                empty_r.append(r_idx)
                continue
            for pos, v in vent.items():
                active_rc.add(pos[0])
                active_rc.add(pos[1])
                av = abs(float(v))
                if av > max_abs:
                    max_abs = av
        for r_idx in empty_r:
            del vmap[r_idx]

        kept = sorted(active_rc)
        if not kept:
            continue

        # Exact dyadic scale 2^{-e} so max_abs * scale in [0.5, 2.0]
        if max_abs > 0.0:
            exp2 = int(round(math.log2(max_abs)))
            scale = Fraction(1, 1 << exp2) if exp2 >= 0 else Fraction(1 << (-exp2), 1)
        else:
            scale = Fraction(1, 1)

        need_remap = len(kept) != blk.dim
        rc_map = {old_i: new_i for new_i, old_i in enumerate(kept)} if need_remap else None

        if not need_remap and scale == 1:
            rblk = PSDBlockSpec(
                name=blk.name,
                dim=len(kept),
                const_entries=const_map,
                var_entries=vmap,
            )
        else:
            if rc_map is None:
                s_const = {pos: v * scale for pos, v in const_map.items()}
                s_vars = {
                    r_idx: {pos: v * scale for pos, v in vent.items()}
                    for r_idx, vent in vmap.items()
                }
            else:
                s_const = {(rc_map[p[0]], rc_map[p[1]]): v * scale for p, v in const_map.items()}
                s_vars = {
                    r_idx: {(rc_map[p[0]], rc_map[p[1]]): v * scale for p, v in vent.items()}
                    for r_idx, vent in vmap.items()
                }
            rblk = PSDBlockSpec(
                name=blk.name,
                dim=len(kept),
                const_entries=s_const,
                var_entries=s_vars,
            )

        raw_blocks.append(rblk)
        raw_meta.append(
            ReducedBlockMeta(
                orig_block_idx=orig_idx,
                orig_dim=blk.dim,
                kept_indices=kept,
                scale_factor=scale,
            )
        )

    # Fast exact column-independence certification among {A_r} via Mersenne prime P = 2^61 - 1.
    # Uses compiled C++20 bitset Gaussian eliminator modp_indep (falls back to Python if missing).
    num_raw = len(N_raw)
    MOD_P = (1 << 61) - 1
    den_inv_cache: Dict[int, int] = {1: 1}
    if num_raw > 0:
        if MODP_INDEP_BIN.exists():
            # Collect block rows block-by-block. First check an initial batch covering >= 8*num_raw rows
            # (nearly always full rank in ~0.05s); if not full rank, scan ALL remaining blocks cleanly!
            def run_modp_batch(block_subset: List[PSDBlockSpec]) -> List[int]:
                rows_bin: List[bytes] = []
                n_rows = 0
                for blk in block_subset:
                    pos_map_mod: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
                    for r_idx, entries in blk.var_entries.items():
                        for pos, val in entries.items():
                            den = val.denominator
                            inv_d = den_inv_cache.get(den)
                            if inv_d is None:
                                d_mod = den % MOD_P
                                if d_mod == 0:
                                    continue
                                inv_d = pow(d_mod, -1, MOD_P)
                                den_inv_cache[den] = inv_d
                            v_mod = ((val.numerator % MOD_P) * inv_d) % MOD_P
                            if v_mod:
                                pos_map_mod.setdefault(pos, []).append((r_idx, v_mod))
                    for pairs in pos_map_mod.values():
                        ln = len(pairs)
                        cols_arr = [c for c, _ in pairs]
                        vals_arr = [v for _, v in pairs]
                        rows_bin.append(struct.pack(f"<I{ln}I{ln}Q", ln, *cols_arr, *vals_arr))
                        n_rows += 1
                with tempfile.TemporaryDirectory() as tmpdir:
                    in_bin = Path(tmpdir) / "rows.bin"
                    out_txt = Path(tmpdir) / "basis.txt"
                    with open(in_bin, "wb") as fb:
                        fb.write(struct.pack("<II", num_raw, n_rows))
                        fb.writelines(rows_bin)
                    subprocess.run([str(MODP_INDEP_BIN), str(in_bin), str(out_txt)], check=True)
                    txt = out_txt.read_text().strip()
                    return [int(tok) for tok in txt.split()] if txt else []

            # Pick blocks with nonempty vars; test first slice holding ~6*num_raw pos entries first
            active_blks = [b for b in raw_blocks if b.var_entries]
            target_rows = max(6 * num_raw, 4096)
            est_rows = 0
            split_idx = 0
            for idx_b, b in enumerate(active_blks):
                # distinct positions <= dim*(dim+1)//2
                est_rows += min(sum(len(v) for v in b.var_entries.values()), (b.dim * (b.dim + 1)) // 2)
                split_idx = idx_b + 1
                if est_rows >= target_rows:
                    break
            indep_r_indices = run_modp_batch(active_blks[:split_idx])
            if len(indep_r_indices) < num_raw and split_idx < len(active_blks):
                indep_r_indices = run_modp_batch(active_blks)
        else:
            basis_mod: Dict[int, Dict[int, int]] = {}
            for blk in raw_blocks:
                if len(basis_mod) == num_raw:
                    break
                pos_map_mod2: Dict[Tuple[int, int], Dict[int, int]] = {}
                for r_idx, entries in blk.var_entries.items():
                    for pos, val in entries.items():
                        den = val.denominator
                        inv_d = den_inv_cache.get(den)
                        if inv_d is None:
                            d_mod = den % MOD_P
                            if d_mod == 0:
                                continue
                            inv_d = pow(d_mod, -1, MOD_P)
                            den_inv_cache[den] = inv_d
                        v_mod = ((val.numerator % MOD_P) * inv_d) % MOD_P
                        if v_mod:
                            pos_map_mod2.setdefault(pos, {})[r_idx] = v_mod
                for row_dict in pos_map_mod2.values():
                    if len(basis_mod) == num_raw:
                        break
                    cur = row_dict
                    while cur:
                        p = min(cur.keys())
                        if p not in basis_mod:
                            inv_p = pow(cur[p], -1, MOD_P)
                            basis_mod[p] = {c: (v * inv_p) % MOD_P for c, v in cur.items()}
                            break
                        b_row = basis_mod[p]
                        fac = cur.pop(p)
                        for c, bv in b_row.items():
                            if c == p:
                                continue
                            nv = (cur.get(c, 0) - fac * bv) % MOD_P
                            if nv == 0:
                                cur.pop(c, None)
                            else:
                                cur[c] = nv
            indep_r_indices = sorted(basis_mod.keys())
    else:
        indep_r_indices = []

    if len(indep_r_indices) == num_raw:
        final_N_cols = N_raw
        final_free_cols = raw_free_cols
        final_blocks = raw_blocks
    else:
        old_to_new = {old_r: new_r for new_r, old_r in enumerate(indep_r_indices)}
        final_N_cols = [N_raw[old_r] for old_r in indep_r_indices]
        final_free_cols = [raw_free_cols[old_r] for old_r in indep_r_indices]
        final_blocks = []
        for rblk in raw_blocks:
            fblk = PSDBlockSpec(name=rblk.name, dim=rblk.dim, const_entries=rblk.const_entries)
            for old_r, entries in rblk.var_entries.items():
                nr = old_to_new.get(old_r)
                if nr is not None:
                    fblk.var_entries[nr] = entries
            final_blocks.append(fblk)

    return True, ReducedLMI(
        sdp=sdp,
        m=len(final_N_cols),
        z0=z0,
        N_cols=final_N_cols,
        pivot_cols=pivot_cols,
        free_cols=final_free_cols,
        blocks=final_blocks,
        block_meta=raw_meta,
    ), None


def write_sdpa_file(
    path: Path,
    m: int,
    c: List[float],
    block_dims: List[int],
    entries: List[Tuple[int, int, int, int, float]],
) -> None:
    with open(path, "w") as f:
        f.write(f"{m} {len(block_dims)}\n")
        f.write(" ".join(f"{v:.17e}" for v in c) + "\n")
        f.write(" ".join(str(d) for d in block_dims) + "\n")
        f.write(f"{len(entries)}\n")
        for mat_idx, blk_idx, r, col, val in entries:
            f.write(f"{mat_idx} {blk_idx} {r} {col} {val:.17e}\n")


def run_cpp_ipm(
    m: int,
    c: List[float],
    block_dims: List[int],
    entries: List[Tuple[int, int, int, int, float]],
    max_iter: int = 140,
    tol: float = 1e-12,
) -> Dict[str, Any]:
    with tempfile.TemporaryDirectory() as tmpdir:
        in_file = Path(tmpdir) / "prob.sdpa"
        out_file = Path(tmpdir) / "sol.json"
        write_sdpa_file(in_file, m, c, block_dims, entries)
        env = dict(os.environ)
        env["VECLIB_MAXIMUM_THREADS"] = "2"
        subprocess.run(
            [str(SDP_IPM_BIN), str(in_file), str(out_file), str(max_iter), f"{tol:.2e}"],
            check=True,
            env=env,
        )
        with open(out_file, "r") as f:
            return json.load(f)


def solve_phase1_lmi_opt(lmi: ReducedLMI, t_max: float = 1.0) -> Dict[str, Any]:
    """
    Solves Phase-I:
      max_{x, t} t   (i.e. min -t)
      s.t. A^{(l)}_0 + sum_{r=0}^{m-1} x_r A^{(l)}_{r+1} - t I_{d_l} >= 0  (l = 0..L-1)
           t_max - t >= 0                                                   (l = L, 1x1)
    Streams SDPA file directly in chunks (avoiding giant Python tuple lists in RAM).
    """
    m_ipm = lmi.m + 1
    t_var = m_ipm
    c = [0.0] * lmi.m + [-1.0]
    L = len(lmi.blocks)
    block_dims = [blk.dim for blk in lmi.blocks] + [1]

    nnz_tot = 2  # Block L has 2 entries
    for blk in lmi.blocks:
        nnz_tot += len(blk.const_entries) + blk.dim
        for vent in blk.var_entries.values():
            nnz_tot += len(vent)

    with tempfile.TemporaryDirectory() as tmpdir:
        in_file = Path(tmpdir) / "prob.sdpa"
        out_file = Path(tmpdir) / "sol.json"
        with open(in_file, "w") as f:
            f.write(f"{m_ipm} {len(block_dims)}\n")
            f.write(" ".join(f"{v:.17e}" for v in c) + "\n")
            f.write(" ".join(str(d) for d in block_dims) + "\n")
            f.write(f"{nnz_tot}\n")
            buf: List[str] = []
            for l_idx, blk in enumerate(lmi.blocks):
                for (i, j), val in blk.const_entries.items():
                    buf.append(f"0 {l_idx} {i} {j} {-float(val):.17e}\n")
                for r_idx, vent in blk.var_entries.items():
                    r_p1 = r_idx + 1
                    for (i, j), val in vent.items():
                        buf.append(f"{r_p1} {l_idx} {i} {j} {float(val):.17e}\n")
                for i in range(blk.dim):
                    buf.append(f"{t_var} {l_idx} {i} {i} -1.00000000000000000e+00\n")
                if len(buf) >= 32768:
                    f.write("".join(buf))
                    buf.clear()
            buf.append(f"0 {L} 0 0 {-float(t_max):.17e}\n")
            buf.append(f"{t_var} {L} 0 0 -1.00000000000000000e+00\n")
            f.write("".join(buf))

        env = dict(os.environ)
        env.setdefault("VECLIB_MAXIMUM_THREADS", "2")
        subprocess.run(
            [str(SDP_IPM_BIN), str(in_file), str(out_file), "150", "1.00e-12"],
            check=True,
            env=env,
        )
        sol = json.loads(out_file.read_text())

    t_star = sol["x"][-1]
    x_star = sol["x"][:-1]
    Y_blocks = sol["Y"][:L]
    eta_cap = sol["Y"][L][0][0]
    return {
        "t_star": t_star,
        "x_star": x_star,
        "Y_blocks": Y_blocks,
        "eta_cap": eta_cap,
        "raw": sol,
    }


def solve_phase2_dual_center(lmi: ReducedLMI, target_dual_obj: float) -> Dict[str, Any]:
    """
    Pushes an infeasible dual certificate strictly into the interior of the PSD cone:
      max_{Y^{(l)}, mu >= 0}  mu
      s.t. Y^{(l)} - mu I_{d_l} >= 0
           sum_l <A^{(l)}_r, Y^{(l)}> = 0         (r = 1..m)
           sum_l Tr(Y^{(l)}) = 1
           sum_l <A^{(l)}_0, Y^{(l)}> <= target_dual_obj < 0
    """
    m = lmi.m
    L = len(lmi.blocks)
    D_tot = sum(blk.dim for blk in lmi.blocks)

    h0 = 0.0
    hr = [0.0] * m
    for blk in lmi.blocks:
        for (i, j), val in blk.const_entries.items():
            if i == j:
                h0 += float(val)
        for r_idx, vent in blk.var_entries.items():
            for (i, j), val in vent.items():
                if i == j:
                    hr[r_idx] += float(val)

    tau_var = m + 1
    sig_var = m + 2
    m_ipm = m + 2
    c = [0.0] * m + [1.0, float(target_dual_obj)]
    block_dims = [blk.dim for blk in lmi.blocks] + [1, 1]

    nnz_tot = 3 + sum(1 for v in hr if v != 0.0) + (1 if h0 != 0.0 else 0)
    for blk in lmi.blocks:
        nnz_tot += len(blk.const_entries) + blk.dim
        for vent in blk.var_entries.values():
            nnz_tot += len(vent)

    with tempfile.TemporaryDirectory() as tmpdir:
        in_file = Path(tmpdir) / "prob.sdpa"
        out_file = Path(tmpdir) / "sol.json"
        with open(in_file, "w") as f:
            f.write(f"{m_ipm} {len(block_dims)}\n")
            f.write(" ".join(f"{v:.17e}" for v in c) + "\n")
            f.write(" ".join(str(d) for d in block_dims) + "\n")
            f.write(f"{nnz_tot}\n")
            buf: List[str] = []
            for l_idx, blk in enumerate(lmi.blocks):
                for r_idx, vent in blk.var_entries.items():
                    r_p1 = r_idx + 1
                    for (i, j), val in vent.items():
                        buf.append(f"{r_p1} {l_idx} {i} {j} {float(val):.17e}\n")
                for i in range(blk.dim):
                    buf.append(f"{tau_var} {l_idx} {i} {i} 1.00000000000000000e+00\n")
                for (i, j), val in blk.const_entries.items():
                    buf.append(f"{sig_var} {l_idx} {i} {j} {float(val):.17e}\n")
                if len(buf) >= 32768:
                    f.write("".join(buf))
                    buf.clear()
            buf.append(f"{sig_var} {L} 0 0 1.00000000000000000e+00\n")
            buf.append(f"0 {L + 1} 0 0 1.00000000000000000e+00\n")
            for r_idx in range(m):
                if hr[r_idx] != 0.0:
                    buf.append(f"{r_idx + 1} {L + 1} 0 0 {hr[r_idx]:.17e}\n")
            buf.append(f"{tau_var} {L + 1} 0 0 {float(D_tot):.17e}\n")
            if h0 != 0.0:
                buf.append(f"{sig_var} {L + 1} 0 0 {h0:.17e}\n")
            f.write("".join(buf))

        env = dict(os.environ)
        env.setdefault("VECLIB_MAXIMUM_THREADS", "2")
        subprocess.run(
            [str(SDP_IPM_BIN), str(in_file), str(out_file), "150", "1.00e-12"],
            check=True,
            env=env,
        )
        sol = json.loads(out_file.read_text())

    mu_star = sol["Y"][L + 1][0][0]
    Y_centered = []
    for l_idx, blk in enumerate(lmi.blocks):
        Yt = [row[:] for row in sol["Y"][l_idx]]
        for i in range(blk.dim):
            Yt[i][i] += mu_star
        Y_centered.append(Yt)

    return {
        "mu_star": mu_star,
        "Y_centered": Y_centered,
        "raw": sol,
    }


def mpmath_polish_dual_center(
    lmi: ReducedLMI,
    target_dual_obj: Fraction,
    dps: int = 85,
    max_iter: int = 70,
) -> Tuple[mp.mpf, List[mp.matrix]]:
    """
    80-digit high-precision mpmath Primal-Dual Nesterov-Todd IPM polisher for Dual-Center,
    used whenever double-precision margin mu_star is ultra-small (< 1e-7) or needs 80-digit polishing.
    """
    mp.mp.dps = dps
    m = lmi.m
    L = len(lmi.blocks)
    D_tot = sum(blk.dim for blk in lmi.blocks)

    def frac_mp(f: Fraction) -> mp.mpf:
        return mp.mpf(f.numerator) / mp.mpf(f.denominator)

    h0 = mp.mpf(0)
    hr = [mp.mpf(0) for _ in range(m)]
    for blk in lmi.blocks:
        for (i, j), val in blk.const_entries.items():
            if i == j:
                h0 += frac_mp(val)
        for r_idx, vent in blk.var_entries.items():
            for (i, j), val in vent.items():
                if i == j:
                    hr[r_idx] += frac_mp(val)

    # Build standard (P)/(D) in mpmath
    m_ipm = m + 2
    tau_idx = m
    sig_idx = m + 1
    c_vec = [mp.mpf(0)] * m + [mp.mpf(1), frac_mp(target_dual_obj)]
    dims = [blk.dim for blk in lmi.blocks] + [1, 1]
    L_tot = len(dims)
    D_all = sum(dims)

    F0 = [mp.zeros(d, d) for d in dims]
    F0[L + 1][0, 0] = mp.mpf(1)

    # Sparse list per block: list of (var_idx, dict[(i,j)->mpf])
    bvars: List[List[Tuple[int, Dict[Tuple[int, int], mp.mpf]]]] = [[] for _ in range(L_tot)]
    for l_idx, blk in enumerate(lmi.blocks):
        for r_idx, vent in blk.var_entries.items():
            bvars[l_idx].append((r_idx, {pos: frac_mp(v) for pos, v in vent.items()}))
        bvars[l_idx].append((tau_idx, {(i, i): mp.mpf(1) for i in range(blk.dim)}))
        if blk.const_entries:
            bvars[l_idx].append((sig_idx, {pos: frac_mp(v) for pos, v in blk.const_entries.items()}))

    bvars[L].append((sig_idx, {(0, 0): mp.mpf(1)}))
    for r_idx in range(m):
        if hr[r_idx] != 0:
            bvars[L + 1].append((r_idx, {(0, 0): hr[r_idx]}))
    bvars[L + 1].append((tau_idx, {(0, 0): mp.mpf(D_tot)}))
    if h0 != 0:
        bvars[L + 1].append((sig_idx, {(0, 0): h0}))

    x = [mp.mpf(0)] * m_ipm
    X = [mp.eye(d) for d in dims]
    Y = [mp.eye(d) for d in dims]

    tol = mp.mpf(10) ** (-dps + 15)

    def mat_inner(A: mp.matrix, B: mp.matrix) -> mp.mpf:
        d = A.rows
        s = mp.mpf(0)
        for i in range(d):
            for j in range(d):
                s += A[i, j] * B[i, j]
        return s

    def symmetrize_mp(A: mp.matrix) -> None:
        d = A.rows
        for i in range(d):
            for j in range(i + 1, d):
                avg = (A[i, j] + A[j, i]) / 2
                A[i, j] = avg
                A[j, i] = avg

    for _ in range(max_iter):
        RP = []
        pinf = mp.mpf(0)
        for l_idx in range(L_tot):
            rp = X[l_idx] + F0[l_idx]
            for v_idx, entries in bvars[l_idx]:
                xv = x[v_idx]
                if xv == 0:
                    continue
                for (i, j), val in entries.items():
                    if i == j:
                        rp[i, i] -= xv * val
                    else:
                        rp[i, j] -= xv * val
                        rp[j, i] -= xv * val
            RP.append(rp)
            pinf += mat_inner(rp, rp)
        pinf = mp.sqrt(pinf)

        rD = list(c_vec)
        for l_idx in range(L_tot):
            Yl = Y[l_idx]
            for v_idx, entries in bvars[l_idx]:
                s = mp.mpf(0)
                for (i, j), val in entries.items():
                    s += val * Yl[i, j] if i == j else 2 * val * Yl[i, j]
                rD[v_idx] -= s
        dinf = mp.sqrt(sum(v * v for v in rD))

        mu = sum(mat_inner(X[l], Y[l]) for l in range(L_tot)) / D_all
        if pinf < tol and dinf < tol and mu < tol:
            break

        # NT scaling per block
        C_nt = []
        lam_nt = []
        RP_tilde = []
        B_scaled = [[] for _ in range(L_tot)]
        H = mp.zeros(m_ipm, m_ipm)

        for l_idx in range(L_tot):
            d = dims[l_idx]
            if d == 1:
                ly = mp.sqrt(Y[l_idx][0, 0])
                lam = mp.sqrt(ly * X[l_idx][0, 0] * ly)
                c_mat = mp.matrix([[ly / mp.sqrt(lam)]])
                lam_vec = [lam]
            else:
                ew_y, ev_y = mp.eigh(Y[l_idx])
                LY = mp.zeros(d, d)
                for i in range(d):
                    for j in range(d):
                        LY[i, j] = ev_y[i, j] * mp.sqrt(max(ew_y[j], mp.mpf("1e-200")))
                M_mat = LY.T * X[l_idx] * LY
                symmetrize_mp(M_mat)
                ew_m, U = mp.eigh(M_mat)
                lam_vec = [mp.sqrt(max(w, mp.mpf("1e-200"))) for w in ew_m]
                c_mat = U.T * LY.T
                for i in range(d):
                    inv_s = 1 / mp.sqrt(lam_vec[i])
                    for j in range(d):
                        c_mat[i, j] *= inv_s

            C_nt.append(c_mat)
            lam_nt.append(lam_vec)
            rpt = c_mat * RP[l_idx] * c_mat.T
            symmetrize_mp(rpt)
            RP_tilde.append(rpt)

            for v_idx, entries in bvars[l_idx]:
                Fm = mp.zeros(d, d)
                for (i, j), val in entries.items():
                    Fm[i, j] = val
                    Fm[j, i] = val
                Bm = c_mat * Fm * c_mat.T
                symmetrize_mp(Bm)
                B_scaled[l_idx].append((v_idx, Bm))

            n_act = len(B_scaled[l_idx])
            for a_i in range(n_act):
                va, Ba = B_scaled[l_idx][a_i]
                for b_i in range(a_i, n_act):
                    vb, Bb = B_scaled[l_idx][b_i]
                    g = mat_inner(Ba, Bb)
                    if va == vb:
                        H[va, va] += g
                    else:
                        H[va, vb] += g
                        H[vb, va] += g

        sigma = mp.mpf("0.2") if max(pinf, dinf) > mp.mpf("1e-6") else mp.mpf("0.05")
        rhs = mp.matrix([-v for v in rD])
        K_list = []
        for l_idx in range(L_tot):
            d = dims[l_idx]
            Kl = mp.zeros(d, d)
            for i in range(d):
                Kl[i, i] = (sigma * mu - lam_nt[l_idx][i] ** 2) / lam_nt[l_idx][i]
            K_list.append(Kl)
            K_plus_RP = Kl + RP_tilde[l_idx]
            for v_idx, Bm in B_scaled[l_idx]:
                rhs[v_idx] += mat_inner(Bm, K_plus_RP)

        for i in range(m_ipm):
            H[i, i] += mp.mpf(10) ** (-dps + 5)
        dx = mp.lu_solve(H, rhs)

        aP_max = mp.mpf(1)
        aD_max = mp.mpf(1)
        dX_list = []
        dY_list = []
        for l_idx in range(L_tot):
            d = dims[l_idx]
            dxt = -RP_tilde[l_idx]
            for v_idx, Bm in B_scaled[l_idx]:
                dxt += dx[v_idx] * Bm
            symmetrize_mp(dxt)
            dyt = K_list[l_idx] - dxt
            symmetrize_mp(dyt)

            # Unscale
            c_inv = mp.inverse(C_nt[l_idx])
            dX_list.append(c_inv * dxt * c_inv.T)
            dY_list.append(C_nt[l_idx].T * dyt * C_nt[l_idx])

            for mat_step, is_p in [(dxt, True), (dyt, False)]:
                S = mp.zeros(d, d)
                for i in range(d):
                    for j in range(d):
                        S[i, j] = mat_step[i, j] / mp.sqrt(lam_nt[l_idx][i] * lam_nt[l_idx][j])
                symmetrize_mp(S)
                ew_s = mp.eigh(S, eigvals_only=True)
                min_e = min(ew_s)
                if min_e < 0:
                    bound = -1 / min_e
                    if is_p:
                        aP_max = min(aP_max, bound)
                    else:
                        aD_max = min(aD_max, bound)

        aP = min(mp.mpf(1), mp.mpf("0.98") * aP_max)
        aD = min(mp.mpf(1), mp.mpf("0.98") * aD_max)
        for i in range(m_ipm):
            x[i] += aP * dx[i]
        for l_idx in range(L_tot):
            X[l_idx] += aP * dX_list[l_idx]
            Y[l_idx] += aD * dY_list[l_idx]
            symmetrize_mp(X[l_idx])
            symmetrize_mp(Y[l_idx])

    mu_star = Y[L + 1][0, 0]
    Y_centered = []
    for l_idx in range(L):
        Yc = Y[l_idx].copy()
        for i in range(dims[l_idx]):
            Yc[i, i] += mu_star
        Y_centered.append(Yc)
    return mu_star, Y_centered


def exact_rational_ldlt(Z: List[List[Fraction]]) -> Optional[Tuple[List[List[Fraction]], List[Fraction]]]:
    """
    Exact rational LDL^T factorization without floating-point arithmetic:
      Z = L * diag(D) * L^T
    with L unit lower-triangular (L_{ii} = 1, L_{ij} = 0 for j > i) and D_i > 0 strictly!
    Returns None if any D_i <= 0.
    """
    d = len(Z)
    L = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    D = [Fraction(0) for _ in range(d)]

    for k in range(d):
        dk = Z[k][k]
        for j in range(k):
            dk -= L[k][j] * L[k][j] * D[j]
        if dk <= 0:
            return None
        D[k] = dk
        for i in range(k + 1, d):
            s = Z[i][k]
            for j in range(k):
                s -= L[i][j] * L[k][j] * D[j]
            L[i][k] = s / dk
    return L, D


def extract_exact_ldlt_certificate(
    lmi: ReducedLMI,
    Y_approx: List[Any],
    verify_sympy: bool = True,
) -> Dict[str, Any]:
    """
    Projects the numerical/mpmath strictly positive-definite dual blocks Y_approx
    onto the EXACT rational dual subspace:
      sum_l <Z_l, A^{(l)}_r> = 0   for all r = 0..m-1,
    checks exact strict negativity:
      sum_l <Z_l, A^{(l)}_0> < 0,
    computes exact rational LDL^T with D_{l, ii} > 0 for every block l,
    lifts exact dual multipliers mu back to the original unreduced equality system E z = f,
    and performs an uncompromising symbolic sympy zero-residual verification!
    """
    L = len(lmi.blocks)
    m = lmi.m

    # Index all upper-triangular entries (l, i, j) with 0 <= i <= j < dim_l
    ut_coords: List[Tuple[int, int, int]] = []
    coord_to_idx: Dict[Tuple[int, int, int], int] = {}
    y_num: List[Any] = []

    for l_idx, blk in enumerate(lmi.blocks):
        Y_blk = Y_approx[l_idx]
        for i in range(blk.dim):
            for j in range(i, blk.dim):
                idx = len(ut_coords)
                ut_coords.append((l_idx, i, j))
                coord_to_idx[(l_idx, i, j)] = idx
                val = Y_blk[i, j] if isinstance(Y_blk, mp.matrix) else Y_blk[i][j]
                y_num.append(val)

    num_y = len(ut_coords)

    def approx_to_dyadic(val: Any, bits: int) -> Fraction:
        Q = 1 << bits
        if isinstance(val, mp.mpf):
            num = int(mp.nint(val * Q))
            return Fraction(num, Q)
        return Fraction(int(round(float(val) * Q)), Q)

    # Shared dyadic denominator ladder Q = 2^bits avoids prime-denominator LCM explosion!
    dyadic_bits_ladder = [6, 8, 10, 12, 14, 16, 20, 24, 28, 32, 40, 52, 68, 90, 120, 160, 220]

    chosen_Z_red = None
    chosen_L_red = None
    chosen_D_red = None
    chosen_y_free: Optional[List[Fraction]] = None
    chosen_dual_obj: Optional[Fraction] = None
    chosen_max_den: Optional[int] = None
    free_y_cols: List[int] = []
    piv_y_exprs: Dict[int, Tuple[Fraction, Dict[int, Fraction]]] = {}
    has_terw_labels = all(
        b.name.startswith(("primal_", "comp_", "w3_")) for b in lmi.sdp.blocks if b.dim >= 1
    )
    used_gram_projection = (num_y > 4000) and has_terw_labels and (m > 0)

    if not used_gram_projection:
        # Exact sparse RREF nullspace projection (num_y <= 4000): emits both Z/L/D and explicit (y, b, dual_matrices)
        eq_rows: List[Tuple[Dict[int, Fraction], Fraction]] = []
        for r_idx in range(m):
            row_dict: Dict[int, Fraction] = {}
            for l_idx, blk in enumerate(lmi.blocks):
                vent = blk.var_entries.get(r_idx)
                if not vent:
                    continue
                for (i, j), val in vent.items():
                    mult = Fraction(1) if i == j else Fraction(2)
                    c_idx = coord_to_idx[(l_idx, i, j)]
                    row_dict[c_idx] = row_dict.get(c_idx, Fraction(0)) + mult * val
            row_dict = {k: v for k, v in row_dict.items() if v != 0}
            eq_rows.append((row_dict, Fraction(0)))

        consistent, piv_y_cols, piv_y_exprs, _ = exact_rref_dict_rows(eq_rows, num_y)
        assert consistent, "Homogeneous system M_eq * y = 0 is always consistent"
        piv_y_set = set(piv_y_cols)
        free_y_cols = [c for c in range(num_y) if c not in piv_y_set]

        for bits in dyadic_bits_ladder:
            max_den = 1 << bits
            y_hat = [Fraction(0)] * num_y
            cur_y_free = [Fraction(0)] * len(free_y_cols)
            for j_free, fcol in enumerate(free_y_cols):
                vf = approx_to_dyadic(y_num[fcol], bits)
                y_hat[fcol] = vf
                cur_y_free[j_free] = vf
            for pcol in piv_y_cols:
                _, free_map = piv_y_exprs[pcol]
                s = Fraction(0)
                for fcol, coeff in free_map.items():
                    s += coeff * y_hat[fcol]
                y_hat[pcol] = s

            dual_obj = Fraction(0)
            for l_idx, blk in enumerate(lmi.blocks):
                for (i, j), val in blk.const_entries.items():
                    mult = Fraction(1) if i == j else Fraction(2)
                    dual_obj += mult * val * y_hat[coord_to_idx[(l_idx, i, j)]]
            if dual_obj >= 0:
                continue

            Z_blocks = []
            L_blocks = []
            D_blocks = []
            all_pd = True
            for l_idx, blk in enumerate(lmi.blocks):
                d = blk.dim
                Z_mat = [[Fraction(0) for _ in range(d)] for _ in range(d)]
                for i in range(d):
                    for j in range(i, d):
                        v = y_hat[coord_to_idx[(l_idx, i, j)]]
                        Z_mat[i][j] = v
                        Z_mat[j][i] = v
                ldlt_res = exact_rational_ldlt(Z_mat)
                if ldlt_res is None:
                    all_pd = False
                    break
                L_mat, D_vec = ldlt_res
                Z_blocks.append(Z_mat)
                L_blocks.append(L_mat)
                D_blocks.append(D_vec)

            if all_pd:
                chosen_Z_red = Z_blocks
                chosen_L_red = L_blocks
                chosen_D_red = D_blocks
                chosen_y_free = cur_y_free
                chosen_dual_obj = dual_obj
                chosen_max_den = max_den
                break
    else:
        # Large-num_y fast path (theory_qudit_sdp.md §6.2): exact m x m weighted-Frobenius Gram projection
        # using C++20 modp_gram_inv (F_{2^61-1}) + exact Dixon p-adic lifting with integer verification!
        MOD_P = (1 << 61) - 1
        dens_set = set()
        for blk in lmi.blocks:
            for vent in blk.var_entries.values():
                for v in vent.values():
                    dens_set.add(v.denominator)
        lcm_A = 1
        for d in dens_set:
            lcm_A = math.lcm(lcm_A, d)

        rows_A: List[Tuple[int, List[Tuple[int, int]]]] = []
        row_y_approx: List[Any] = []
        for l_idx, blk in enumerate(lmi.blocks):
            Yb = Y_approx[l_idx]
            pos_map: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
            for r_idx, vent in blk.var_entries.items():
                for (i, j), v in vent.items():
                    iv = v.numerator * (lcm_A // v.denominator)
                    if iv:
                        pos_map.setdefault((i, j), []).append((r_idx, iv))
            for (i, j), pairs in pos_map.items():
                rows_A.append((1 if i == j else 2, pairs))
                val = Yb[i, j] if isinstance(Yb, mp.matrix) else Yb[i][j]
                row_y_approx.append(val)

        num_rows_A = len(rows_A)
        invG_rows: Optional[List[List[int]]] = None
        if MODP_GRAM_INV_BIN.exists() and (lcm_A % MOD_P != 0):
            with tempfile.TemporaryDirectory() as td:
                in_b = Path(td) / "gram.bin"
                inv_b = Path(td) / "inv.bin"
                buf = [struct.pack("<II", m, num_rows_A)]
                for w_int, pairs in rows_A:
                    ln = len(pairs)
                    cols = [c for c, _ in pairs]
                    vals = [iv % MOD_P for _, iv in pairs]
                    buf.append(struct.pack(f"<QI{ln}I{ln}Q", w_int, ln, *cols, *vals))
                in_b.write_bytes(b"".join(buf))
                proc = subprocess.run([str(MODP_GRAM_INV_BIN), str(in_b), str(inv_b)])
                if proc.returncode == 0:
                    raw_inv = inv_b.read_bytes()
                    m_chk = struct.unpack_from("<I", raw_inv, 0)[0]
                    if m_chk == m:
                        invG_rows = [list(struct.unpack_from(f"<{m}Q", raw_inv, 4 + r * m * 8)) for r in range(m)]

        def wang_recon(a_val: int, mod_val: int) -> Optional[Fraction]:
            r0, r1 = mod_val, a_val % mod_val
            t0_, t1_ = 0, 1
            bound = math.isqrt(mod_val // 2)
            while r1 > bound:
                q_div = r0 // r1
                r0, r1 = r1, r0 - q_div * r1
                t0_, t1_ = t1_, t0_ - q_div * t1_
            if t1_ < 0:
                r1, t1_ = -r1, -t1_
            if t1_ == 0 or math.gcd(abs(r1), t1_) != 1:
                return None
            return Fraction(r1, t1_)

        def matvec_G_int(v: List[int]) -> List[int]:
            out = [0] * m
            for w_int, pairs in rows_A:
                u = 0
                for c, iv in pairs:
                    u += iv * v[c]
                if u:
                    wu = w_int * u
                    for c, iv in pairs:
                        out[c] += wu * iv
            return out

        def solve_gram_dixon(rhs_int: List[int]) -> Optional[List[Fraction]]:
            if all(v == 0 for v in rhs_int):
                return [Fraction(0)] * m
            if invG_rows is None:
                return None
            b_rem = list(rhs_int)
            x_adic = [0] * m
            p_pow = 1
            check_steps = {1, 2, 4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024}
            for step in range(1, 2401):
                b_mod = [val % MOD_P for val in b_rem]
                d_t = [sum(invG_rows[i][j] * b_mod[j] for j in range(m)) % MOD_P for i in range(m)]
                for i in range(m):
                    x_adic[i] += d_t[i] * p_pow
                p_pow *= MOD_P
                Gd = matvec_G_int(d_t)
                all_zero = True
                for i in range(m):
                    diff = b_rem[i] - Gd[i]
                    if diff % MOD_P != 0:
                        return None
                    nv = diff // MOD_P
                    b_rem[i] = nv
                    if nv != 0:
                        all_zero = False
                if all_zero or (step in check_steps) or (step > 1024 and step % 200 == 0):
                    cand: List[Fraction] = []
                    ok_rec = True
                    for i in range(m):
                        rr = wang_recon(x_adic[i], p_pow)
                        if rr is None:
                            ok_rec = False
                            break
                        cand.append(rr)
                    if ok_rec:
                        den_c = 1
                        for rr in cand:
                            den_c = math.lcm(den_c, rr.denominator)
                        num_c = [rr.numerator * (den_c // rr.denominator) for rr in cand]
                        g_chk = matvec_G_int(num_c)
                        if all(g_chk[i] == rhs_int[i] * den_c for i in range(m)):
                            return cand
            return None

        dm_G_fallback = None
        for bits in dyadic_bits_ladder:
            if bits < 12:
                continue
            max_den = 1 << bits
            Q_scale = 1 << bits
            y0_hat = [approx_to_dyadic(y_num[idx], bits) for idx in range(num_y)]

            def approx_int_num(val: Any) -> int:
                if isinstance(val, mp.mpf):
                    return int(mp.nint(val * Q_scale))
                return int(round(float(val) * Q_scale))

            y0_row_nums = [approx_int_num(val) for val in row_y_approx]
            rhs_int = [0] * m
            for r_row, (w_int, pairs) in enumerate(rows_A):
                wy = w_int * y0_row_nums[r_row]
                if wy:
                    for c, iv in pairs:
                        rhs_int[c] -= wy * iv

            beta_sol = solve_gram_dixon(rhs_int)
            if beta_sol is not None:
                scale_bq = Fraction(lcm_A, Q_scale)
                alpha_frac = [b_v * scale_bq for b_v in beta_sol]
            else:
                from sympy.polys.matrices import DomainMatrix

                if dm_G_fallback is None:
                    G_sp: Dict[Tuple[int, int], Any] = {}
                    for w_int, pairs in rows_A:
                        wqq = sp.QQ(w_int)
                        for a_i, (ra, va) in enumerate(pairs):
                            wva = wqq * sp.QQ(va)
                            G_sp[(ra, ra)] = G_sp.get((ra, ra), sp.QQ(0)) + wva * sp.QQ(va)
                            for b_i in range(a_i + 1, len(pairs)):
                                rb, vb = pairs[b_i]
                                pr = wva * sp.QQ(vb)
                                r1, r2 = (ra, rb) if ra < rb else (rb, ra)
                                G_sp[(r1, r2)] = G_sp.get((r1, r2), sp.QQ(0)) + pr
                                G_sp[(r2, r1)] = G_sp[(r1, r2)]
                    g_rows: Dict[int, Dict[int, Any]] = {}
                    for (ra, rb), val in G_sp.items():
                        if val:
                            g_rows.setdefault(ra, {})[rb] = val
                    dm_G_fallback = DomainMatrix(g_rows, (m, m), sp.QQ)
                r_rows: Dict[int, Dict[int, Any]] = {
                    c: {0: sp.QQ(rhs_int[c])} for c in range(m) if rhs_int[c] != 0
                }
                alpha_dm = dm_G_fallback.lu_solve(DomainMatrix(r_rows, (m, 1), sp.QQ))
                scale_bq = Fraction(lcm_A, Q_scale)
                alpha_frac = [
                    Fraction(int(alpha_dm[r_idx, 0].element.numerator), int(alpha_dm[r_idx, 0].element.denominator)) * scale_bq
                    for r_idx in range(m)
                ]

            Z_blocks = []
            L_blocks = []
            D_blocks = []
            dual_obj = Fraction(0)
            all_pd = True
            for l_idx, blk in enumerate(lmi.blocks):
                d = blk.dim
                Z_mat = [[Fraction(0) for _ in range(d)] for _ in range(d)]
                for i in range(d):
                    for j in range(i, d):
                        v = y0_hat[coord_to_idx[(l_idx, i, j)]]
                        Z_mat[i][j] = v
                        Z_mat[j][i] = v
                for r_idx, vent in blk.var_entries.items():
                    ar = alpha_frac[r_idx]
                    if ar == 0:
                        continue
                    for (i, j), val in vent.items():
                        Z_mat[i][j] += ar * val
                        if i != j:
                            Z_mat[j][i] += ar * val
                for (i, j), val in blk.const_entries.items():
                    mult = Fraction(1) if i == j else Fraction(2)
                    dual_obj += mult * val * Z_mat[i][j]
                ldlt_res = exact_rational_ldlt(Z_mat)
                if ldlt_res is None:
                    all_pd = False
                    break
                L_mat, D_vec = ldlt_res
                Z_blocks.append(Z_mat)
                L_blocks.append(L_mat)
                D_blocks.append(D_vec)

            if dual_obj < 0 and all_pd:
                chosen_Z_red = Z_blocks
                chosen_L_red = L_blocks
                chosen_D_red = D_blocks
                chosen_y_free = []
                chosen_dual_obj = dual_obj
                chosen_max_den = max_den
                break

    if (
        chosen_Z_red is None
        or chosen_L_red is None
        or chosen_D_red is None
        or chosen_dual_obj is None
    ):
        raise RuntimeError("Exact rational LDL^T rounding failed across dyadic ladder; needs higher dps polish.")

    # Unscale dyadic equilibration and embed reduced blocks back into ALL original active blocks
    # (padding any identically-zero trimmed rows/cols with Z_{ii} = 1, L_{ii} = 1, D_{ii} = 1 > 0)
    orig_sdp = lmi.sdp
    M = len(orig_sdp.var_names)
    num_eq = len(orig_sdp.equalities)
    active_orig_indices = [idx for idx, b in enumerate(orig_sdp.blocks) if b.dim >= 1]
    active_orig_blocks = [orig_sdp.blocks[idx] for idx in active_orig_indices]
    orig_to_red = {meta.orig_block_idx: r_i for r_i, meta in enumerate(lmi.block_meta)}

    chosen_Z: List[List[List[Fraction]]] = []
    chosen_L: List[List[List[Fraction]]] = []
    chosen_D: List[List[Fraction]] = []

    for orig_idx in active_orig_indices:
        oblk = orig_sdp.blocks[orig_idx]
        d_full = oblk.dim
        Z_full = [[Fraction(1 if i == j else 0) for j in range(d_full)] for i in range(d_full)]
        L_full = [[Fraction(1 if i == j else 0) for j in range(d_full)] for i in range(d_full)]
        D_full = [Fraction(1) for _ in range(d_full)]

        if orig_idx in orig_to_red:
            r_i = orig_to_red[orig_idx]
            meta = lmi.block_meta[r_i]
            sc = meta.scale_factor
            kept = meta.kept_indices
            Zr = chosen_Z_red[r_i]
            Lr = chosen_L_red[r_i]
            Dr = chosen_D_red[r_i]
            for a_loc, a_glob in enumerate(kept):
                D_full[a_glob] = Dr[a_loc] * sc
                for b_loc, b_glob in enumerate(kept):
                    Z_full[a_glob][b_glob] = Zr[a_loc][b_loc] * sc
                    L_full[a_glob][b_glob] = Lr[a_loc][b_loc]

        chosen_Z.append(Z_full)
        chosen_L.append(L_full)
        chosen_D.append(D_full)

    L_full_count = len(active_orig_blocks)

    g_vec = [Fraction(0)] * M
    for l_idx, oblk in enumerate(active_orig_blocks):
        Zl = chosen_Z[l_idx]
        for s, entries in oblk.var_entries.items():
            acc = Fraction(0)
            for (i, j), val in entries.items():
                mult = Fraction(1) if i == j else Fraction(2)
                acc += mult * val * Zl[i][j]
            g_vec[s] += acc

    # Solve E^T mu = -g  (M equations in num_eq unknowns mu_0..mu_{num_eq-1})
    et_rows: List[Tuple[Dict[int, Fraction], Fraction]] = []
    for s in range(M):
        rdict: Dict[int, Fraction] = {}
        for k_eq, (_, coeffs, _) in enumerate(orig_sdp.equalities):
            if s in coeffs:
                rdict[k_eq] = coeffs[s]
        et_rows.append((rdict, -g_vec[s]))

    et_ok, piv_mu_cols, piv_mu_exprs, _ = exact_rref_dict_rows(et_rows, num_eq)
    assert et_ok, "E^T mu = -g MUST be consistent since N^T g = 0 in exact arithmetic!"

    mu_eq = [Fraction(0)] * num_eq
    for pcol in piv_mu_cols:
        mu_eq[pcol] = piv_mu_exprs[pcol][0]  # set any redundant equality multipliers to 0

    # Verify exact original identity and dual objective in Fractions AND symbolically in sympy!
    orig_const_term = Fraction(0)
    for l_idx, oblk in enumerate(active_orig_blocks):
        Zl = chosen_Z[l_idx]
        for (i, j), val in oblk.const_entries.items():
            mult = Fraction(1) if i == j else Fraction(2)
            orig_const_term += mult * val * Zl[i][j]
    for k_eq, (_, _, rhs) in enumerate(orig_sdp.equalities):
        orig_const_term -= mu_eq[k_eq] * rhs

    assert orig_const_term == chosen_dual_obj, f"Dual obj mismatch: {orig_const_term} vs {chosen_dual_obj}"
    assert orig_const_term < 0, "Dual objective must be strictly negative!"

    if verify_sympy:
        # Uncompromising full symbolic sympy check
        for l_idx in range(L_full_count):
            d = active_orig_blocks[l_idx].dim
            Z_sp = sp.Matrix([[sp.Rational(v.numerator, v.denominator) for v in row] for row in chosen_Z[l_idx]])
            L_sp = sp.Matrix([[sp.Rational(v.numerator, v.denominator) for v in row] for row in chosen_L[l_idx]])
            D_list_sp = [sp.Rational(v.numerator, v.denominator) for v in chosen_D[l_idx]]
            for ii, d_val in enumerate(D_list_sp):
                assert d_val > 0, f"Block {l_idx} D[{ii}] = {d_val} is not strictly positive!"
            D_sp = sp.diag(*D_list_sp)
            diff_sp = Z_sp - L_sp * D_sp * L_sp.T
            assert diff_sp == sp.zeros(d, d), f"Symbolic LDL^T mismatch in block {l_idx}!"

        # Check every variable's exact cancellation in sympy
        for s in range(M):
            lhs_sp = sp.Rational(0)
            for l_idx, oblk in enumerate(active_orig_blocks):
                if s in oblk.var_entries:
                    for (i, j), val in oblk.var_entries[s].items():
                        mult = 1 if i == j else 2
                        z_ij = chosen_Z[l_idx][i][j]
                        lhs_sp += (
                            mult
                            * sp.Rational(val.numerator, val.denominator)
                            * sp.Rational(z_ij.numerator, z_ij.denominator)
                        )
            for k_eq, (_, coeffs, _) in enumerate(orig_sdp.equalities):
                if s in coeffs:
                    c_val = coeffs[s]
                    m_val = mu_eq[k_eq]
                    lhs_sp += sp.Rational(c_val.numerator, c_val.denominator) * sp.Rational(
                        m_val.numerator, m_val.denominator
                    )
            assert lhs_sp == 0, f"Variable {orig_sdp.var_names[s]} cancellation failed: {lhs_sp}"

        obj_sp = sp.Rational(0)
        for l_idx, oblk in enumerate(active_orig_blocks):
            for (i, j), val in oblk.const_entries.items():
                mult = 1 if i == j else 2
                z_ij = chosen_Z[l_idx][i][j]
                obj_sp += (
                    mult
                    * sp.Rational(val.numerator, val.denominator)
                    * sp.Rational(z_ij.numerator, z_ij.denominator)
                )
        for k_eq, (_, _, rhs) in enumerate(orig_sdp.equalities):
            m_val = mu_eq[k_eq]
            obj_sp -= sp.Rational(m_val.numerator, m_val.denominator) * sp.Rational(
                rhs.numerator, rhs.denominator
            )
        assert obj_sp < 0 and obj_sp == sp.Rational(
            chosen_dual_obj.numerator, chosen_dual_obj.denominator
        ), "Symbolic dual objective check failed!"

    # Check dual_matrices vs clean_diag congruence S = diag(s_0, ..., s_{d-1})
    # Note: we construct Z_out, L_out, D_out, and A_terms_out in clean_diag basis when present,
    # keeping exact weak duality AND Z_out + A_out^*(y) == 0 simultaneously!
    Z_out: List[List[List[Fraction]]] = []
    L_out: List[List[List[Fraction]]] = []
    D_out: List[List[Fraction]] = []
    for l_idx, oblk in enumerate(active_orig_blocks):
        if oblk.clean_diag is None:
            Z_out.append(chosen_Z[l_idx])
            L_out.append(chosen_L[l_idx])
            D_out.append(chosen_D[l_idx])
        else:
            S = oblk.clean_diag
            d_full = oblk.dim
            Zc = [[chosen_Z[l_idx][i][j] / (S[i] * S[j]) for j in range(d_full)] for i in range(d_full)]
            Lc = [[(chosen_L[l_idx][i][j] * S[j]) / S[i] for j in range(d_full)] for i in range(d_full)]
            Dc = [chosen_D[l_idx][i] / (S[i] * S[i]) for i in range(d_full)]
            Z_out.append(Zc)
            L_out.append(Lc)
            D_out.append(Dc)
            if verify_sympy:
                ldlt_chk = exact_rational_ldlt(Zc)
                assert ldlt_chk is not None and ldlt_chk == (Lc, Dc), f"Congruence LDL^T check failed at {oblk.name}"

    dual_extra_fields: Dict[str, Any] = {}
    if not used_gram_projection:
        fcol_to_j = {fcol: j_idx for j_idx, fcol in enumerate(free_y_cols)}
        assert chosen_y_free is not None
        y_conic: List[Fraction] = list(chosen_y_free)
        b_conic: List[Fraction] = [Fraction(0) for _ in range(len(free_y_cols))]

        for r_i, rblk in enumerate(lmi.blocks):
            for (a_loc, b_loc), val in rblk.const_entries.items():
                mult = Fraction(1) if a_loc == b_loc else Fraction(2)
                c_idx = coord_to_idx[(r_i, a_loc, b_loc)]
                if c_idx in fcol_to_j:
                    b_conic[fcol_to_j[c_idx]] += mult * val
                else:
                    _, free_map = piv_y_exprs[c_idx]
                    for fcol, coeff in free_map.items():
                        b_conic[fcol_to_j[fcol]] += mult * val * coeff

        pad_var_idx = len(y_conic)
        need_pad_var = False
        dual_matrices_spec: List[Dict[str, Any]] = []

        for l_idx, orig_idx in enumerate(active_orig_indices):
            oblk = orig_sdp.blocks[orig_idx]
            d_full = oblk.dim
            S = oblk.clean_diag
            a_terms: List[List[Any]] = []

            if orig_idx in orig_to_red:
                r_i = orig_to_red[orig_idx]
                meta = lmi.block_meta[r_i]
                sc = meta.scale_factor
                kept = meta.kept_indices
                kept_set = set(kept)

                for a_loc in range(len(kept)):
                    a_glob = kept[a_loc]
                    for b_loc in range(a_loc, len(kept)):
                        b_glob = kept[b_loc]
                        s_scale = (S[a_glob] * S[b_glob]) if S is not None else Fraction(1)
                        c_idx = coord_to_idx[(r_i, a_loc, b_loc)]
                        if c_idx in fcol_to_j:
                            a_terms.append([fcol_to_j[c_idx], a_glob, b_glob, frac_to_str(-sc / s_scale)])
                        else:
                            _, free_map = piv_y_exprs[c_idx]
                            for fcol, coeff in sorted(free_map.items()):
                                if coeff != 0:
                                    a_terms.append([fcol_to_j[fcol], a_glob, b_glob, frac_to_str((-sc * coeff) / s_scale)])

                for idx_pad in range(d_full):
                    if idx_pad not in kept_set:
                        need_pad_var = True
                        s_scale = (S[idx_pad] * S[idx_pad]) if S is not None else Fraction(1)
                        a_terms.append([pad_var_idx, idx_pad, idx_pad, frac_to_str(Fraction(-1, 1) / s_scale)])
            else:
                for idx_pad in range(d_full):
                    need_pad_var = True
                    s_scale = (S[idx_pad] * S[idx_pad]) if S is not None else Fraction(1)
                    a_terms.append([pad_var_idx, idx_pad, idx_pad, frac_to_str(Fraction(-1, 1) / s_scale)])

            dual_matrices_spec.append({"symmetric_terms": True, "A_terms": a_terms})

        if need_pad_var:
            y_conic.append(Fraction(1))
            b_conic.append(Fraction(0))

        assert sum(bi * yi for bi, yi in zip(b_conic, y_conic)) == chosen_dual_obj
        dual_extra_fields["y"] = [frac_to_str(v) for v in y_conic]
        dual_extra_fields["b"] = [frac_to_str(v) for v in b_conic]
        dual_extra_fields["dual_matrices"] = dual_matrices_spec
    else:
        dual_extra_fields["verify_mode"] = "terwilliger_cleanroom"

    n_meta = int(orig_sdp.metadata.get("n", 0))
    d_meta = int(orig_sdp.metadata.get("d", 0))
    sym_alg = str(orig_sdp.metadata.get("symmetry_algebra", "Terwilliger"))
    clean_meta = {
        k: (frac_to_str(v) if isinstance(v, Fraction) else v)
        for k, v in orig_sdp.metadata.items()
        if not isinstance(v, float)
    }

    cert: Dict[str, Any] = {
        "type": "rational_sdp_dual",
        "certificate_type": "rational_sdp_dual",
        "problem_name": orig_sdp.problem_name,
        "n": n_meta,
        "d": d_meta,
        "symmetry_algebra": sym_alg,
        "include_proj": bool(orig_sdp.metadata.get("include_proj", True)),
        "include_pt3": bool(orig_sdp.metadata.get("include_pt3", d_meta in (3, 4))),
        "metadata": clean_meta,
        "field": "Q",
        "max_rounding_denominator_bound": chosen_max_den,
        "dual_objective_value": frac_to_str(chosen_dual_obj),
        **dual_extra_fields,
        "blocks": [
            {
                "label": active_orig_blocks[l_idx].name,
                "dim": active_orig_blocks[l_idx].dim,
                "Z": [[frac_to_str(v) for v in row] for row in Z_out[l_idx]],
                "L": [[frac_to_str(v) for v in row] for row in L_out[l_idx]],
                "D": [frac_to_str(v) for v in D_out[l_idx]],
            }
            for l_idx in range(L_full_count)
        ],
        "primal_variables": orig_sdp.var_names,
        "equality_constraints": [
            {
                "name": eq_name,
                "coeffs": {orig_sdp.var_names[s]: frac_to_str(v) for s, v in sorted(coeffs.items())},
                "rhs": frac_to_str(rhs),
                "dual_multiplier_y": frac_to_str(mu_eq[k_eq]),
            }
            for k_eq, (eq_name, coeffs, rhs) in enumerate(orig_sdp.equalities)
        ],
        "primal_psd_specs": [
            {
                "label": active_orig_blocks[l_idx].name,
                "dim": active_orig_blocks[l_idx].dim,
                "primal_const_upper": [
                    [
                        i,
                        j,
                        frac_to_str(
                            v * (active_orig_blocks[l_idx].clean_diag[i] * active_orig_blocks[l_idx].clean_diag[j])
                            if active_orig_blocks[l_idx].clean_diag is not None
                            else v
                        ),
                    ]
                    for (i, j), v in sorted(active_orig_blocks[l_idx].const_entries.items())
                ],
                "primal_var_upper": {
                    orig_sdp.var_names[s]: [
                        [
                            i,
                            j,
                            frac_to_str(
                                v * (active_orig_blocks[l_idx].clean_diag[i] * active_orig_blocks[l_idx].clean_diag[j])
                                if active_orig_blocks[l_idx].clean_diag is not None
                                else v
                            ),
                        ]
                        for (i, j), v in sorted(vent.items())
                    ]
                    for s, vent in sorted(active_orig_blocks[l_idx].var_entries.items())
                },
            }
            for l_idx in range(L_full_count)
        ],
    }
    return cert


def solve_and_certify_sdp(
    sdp: ExactBlockSDP,
    verify_sympy: bool = True,
    polish_threshold: float = 1e-10,
    verbose: bool = True,
) -> Dict[str, Any]:
    """
    End-to-end solver & exact rational LDL^T certifier for an ExactBlockSDP.
    Returns dict with status in {"FEASIBLE", "INFEASIBLE_CERTIFIED"} and exact certificate if infeasible.
    """
    t0 = time.time()
    consistent, lmi, farkas_u = reduce_sdp_exact(sdp)
    if not consistent:
        if verbose:
            print(f"[{sdp.problem_name}] Linear equalities alone are infeasible (1D Farkas)!")
        return {
            "status": "INFEASIBLE_LINEAR_FARKAS",
            "farkas_u": [frac_to_str(v) for v in (farkas_u or [])],
            "elapsed_sec": time.time() - t0,
        }

    assert lmi is not None
    if verbose:
        dims_summary = [b.dim for b in lmi.blocks if b.dim > 1]
        n_ineq = sum(1 for b in lmi.blocks if b.dim == 1)
        print(
            f"[{sdp.problem_name}] Reduced to m={lmi.m} free vars, "
            f"{len(dims_summary)} matrix blocks (max dim={max(dims_summary) if dims_summary else 0}), "
            f"{n_ineq} scalar ineq blocks"
        )

    p1 = solve_phase1_lmi_opt(lmi, t_max=1.0)
    t_star = p1["t_star"]
    if verbose:
        print(
            f"[{sdp.problem_name}] Phase-1 LMI-Opt: t* = {t_star:.12e} "
            f"(iters={p1['raw']['iterations']}, gap={p1['raw']['rel_gap']:.2e}, "
            f"pinf={p1['raw']['rel_pinf']:.2e}, dinf={p1['raw']['rel_dinf']:.2e})"
        )

    if t_star >= -1e-9:
        # Reconstruct full primal z* = z0 + N * x*
        M = len(sdp.var_names)
        z_float = [float(v) for v in lmi.z0]
        for r_idx, col_vec in enumerate(lmi.N_cols):
            xr = p1["x_star"][r_idx]
            for s, coeff in col_vec.items():
                z_float[s] += xr * float(coeff)
        return {
            "status": "FEASIBLE",
            "t_star": t_star,
            "z_star": {sdp.var_names[s]: z_float[s] for s in range(M)},
            "elapsed_sec": time.time() - t0,
        }

    # Infeasible (t* < 0): push dual certificate strictly into PSD interior via Phase-2 Dual-Center
    target_obj_float = 0.5 * t_star
    p2 = solve_phase2_dual_center(lmi, target_dual_obj=target_obj_float)
    mu_star = p2["mu_star"]
    if verbose:
        print(
            f"[{sdp.problem_name}] Phase-2 Dual-Center: mu* = {mu_star:.12e} "
            f"(target_obj={target_obj_float:.6e}, iters={p2['raw']['iterations']})"
        )

    Y_for_rounding: List[Any] = p2["Y_centered"]
    need_mpmath = (mu_star < polish_threshold) or (abs(t_star) < polish_threshold)

    if not need_mpmath:
        try:
            cert = extract_exact_ldlt_certificate(lmi, Y_for_rounding, verify_sympy=verify_sympy)
            if verbose:
                print(
                    f"[{sdp.problem_name}] EXACT RATIONAL LDL^T CERTIFIED! "
                    f"dual_obj = {cert['dual_objective_value']} ({float(Fraction(cert['dual_objective_value'])):.6e}), "
                    f"max_den_bound = {cert['max_rounding_denominator_bound']}, "
                    f"time = {time.time() - t0:.2f}s"
                )
            return {
                "status": "INFEASIBLE_CERTIFIED",
                "t_star": t_star,
                "mu_star": mu_star,
                "certificate": cert,
                "elapsed_sec": time.time() - t0,
            }
        except RuntimeError:
            if verbose:
                print(f"[{sdp.problem_name}] Double-precision rounding needed higher precision; escalating to 85-digit mpmath polish...")
            need_mpmath = True

    if need_mpmath:
        target_frac = Fraction(target_obj_float).limit_denominator(10**12)
        if target_frac >= 0:
            target_frac = Fraction(-1, 10**12)
        mu_mp, Y_mp = mpmath_polish_dual_center(lmi, target_dual_obj=target_frac, dps=85, max_iter=80)
        if verbose:
            print(f"[{sdp.problem_name}] 85-digit mpmath polish complete: mu_mp = {mp.nstr(mu_mp, 12)}")
        cert = extract_exact_ldlt_certificate(lmi, Y_mp, verify_sympy=verify_sympy)
        if verbose:
            print(
                f"[{sdp.problem_name}] EXACT RATIONAL LDL^T CERTIFIED (via 85-digit mpmath)! "
                f"dual_obj = {cert['dual_objective_value']} ({float(Fraction(cert['dual_objective_value'])):.6e}), "
                f"max_den_bound = {cert['max_rounding_denominator_bound']}, "
                f"time = {time.time() - t0:.2f}s"
            )
        return {
            "status": "INFEASIBLE_CERTIFIED",
            "t_star": t_star,
            "mu_star": float(mu_mp),
            "certificate": cert,
            "elapsed_sec": time.time() - t0,
        }

    raise RuntimeError("Unreachable")


def make_shadow_certificate(
    n: int,
    d: int,
    A_w: List[Fraction],
    S_k: List[Fraction],
) -> Dict[str, Any]:
    """
    Creates an exact zero-float Schema Type B `rational_shadow` certificate when S_k < 0.
    Verified cleanly by cleanroom_verify_sdp.py AND Lean 4!
    """
    neg = [(k, sk) for k, sk in enumerate(S_k) if sk < 0]
    assert neg, f"No negative Rains shadow S_k found for AME({n},{d})"
    k_best, sk_best = min(neg, key=lambda kv: kv[1])
    return {
        "type": "rational_shadow",
        "certificate_type": "rational_shadow",
        "problem_name": f"AME({n},{d})",
        "n": n,
        "d": d,
        "delta": (n // 2) + 1,
        "field": "Q",
        "shadow_index": k_best,
        "shadow_value": frac_to_str(sk_best),
        "A_w": [frac_to_str(v) for v in A_w],
        "S_k": [frac_to_str(v) for v in S_k],
    }
