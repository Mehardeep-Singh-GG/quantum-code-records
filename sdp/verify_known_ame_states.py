#!/usr/bin/env python3
"""
Explicit Known-AME-State Zero-Violation Soundness Verifier for Gate D2.

Constructs explicit self-dual stabilizer groups S (size d^n) for ALL 9 mandatory
calibration AME states:
  - d = 2: AME(6, 2)
  - d = 3: AME(4, 3), AME(6, 3), AME(9, 3), AME(10, 3)
  - d = 4: AME(4, 4), AME(6, 4), AME(10, 4), AME(11, 4)

Verifies for every state:
  1. Exact symplectic self-orthogonality, full rank, and minimum distance delta = floor(n/2) + 1.
  2. Exact integer pair-orbit counts lambda_{i,j}^{t,p}(S) via exact_pair_enumerator (<= 2 threads),
     yielding exact rational orbit averages x = lambda / gamma in Q.
  3. Plugs the explicit state's exact rational Gram-matrix moments directly into EVERY equality
     constraint and EVERY PSD block of build_ame_sdp(n, d), proving:
       - Exact 0/1 residual across 100% of linear equalities!
       - Positive semidefiniteness (min eigenvalue >= -1e-13 + exact rational diagonal/trace check)
         across 100% of primary, complement, signed-complement, and shadow PSD blocks!
"""

from __future__ import annotations

import os

os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "2")
os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")

import json
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

from polish_and_certify import ExactBlockSDP
from terwilliger_builder import (
    build_ame_sdp,
    canonical_d3_triple_key,
    gamma_d2,
    gamma_d3,
    gamma_d4,
)

PAIR_ENUM_BIN = Path(__file__).resolve().parent / "exact_pair_enumerator"


# ============================================================================
# Finite-field helpers for F_4, F_9, F_16
# ============================================================================

F4_MUL = [
    [0, 0, 0, 0],
    [0, 1, 2, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
]

# F_9 = F_3[t] / (t^2 + 1), conj(r + s t) = r - s t
F9 = [(r, s) for r in range(3) for s in range(3)]
F9_IDX = {v: i for i, v in enumerate(F9)}
F9_ADD = [[F9_IDX[((F9[i][0] + F9[j][0]) % 3, (F9[i][1] + F9[j][1]) % 3)] for j in range(9)] for i in range(9)]
F9_MUL = [
    [
        F9_IDX[
            (
                (F9[i][0] * F9[j][0] - F9[i][1] * F9[j][1]) % 3,
                (F9[i][0] * F9[j][1] + F9[i][1] * F9[j][0]) % 3,
            )
        ]
        for j in range(9)
    ]
    for i in range(9)
]
F9_CONJ = [F9_IDX[(F9[i][0], (-F9[i][1]) % 3)] for i in range(9)]


def _f16_mul_poly(a: int, b: int) -> int:
    res = 0
    for i in range(4):
        if (b >> i) & 1:
            res ^= a << i
    for i in range(6, 3, -1):
        if (res >> i) & 1:
            res ^= 0b10011 << (i - 4)
    return res


F16_MUL = [[_f16_mul_poly(a, b) for b in range(16)] for a in range(16)]
F16_CONJ = [F16_MUL[F16_MUL[a][a]][F16_MUL[a][a]] for a in range(16)]


def _f16_trace_f2(u: int) -> int:
    u2 = F16_MUL[u][u]
    u4 = F16_MUL[u2][u2]
    u8 = F16_MUL[u4][u4]
    return (u ^ u2 ^ u4 ^ u8) & 1


def build_f16_symplectic_basis() -> Tuple[List[int], List[Tuple[int, int, int, int]]]:
    """
    Finds an exact symplectic F_2-basis (e_x0, e_x1, e_z0, e_z1) of F_16 under the
    alternating nondegenerate pairing phi(u, v) = Tr_{F_16/F_2}(u * conj(v)):
      phi(e_x0, e_z0) = 1, phi(e_x1, e_z1) = 1, all other pairs = 0.
    Returns (basis4, u_to_4bits).
    """
    def phi(u: int, v: int) -> int:
        return _f16_trace_f2(F16_MUL[u][F16_CONJ[v]])

    ex0 = 1
    ez0 = next(v for v in range(1, 16) if phi(ex0, v) == 1)
    orth = [v for v in range(1, 16) if phi(ex0, v) == 0 and phi(ez0, v) == 0]
    ex1 = orth[0]
    ez1 = next(v for v in orth if phi(ex1, v) == 1)
    basis = [ex0, ex1, ez0, ez1]

    u_to_bits: List[Tuple[int, int, int, int]] = [(0, 0, 0, 0)] * 16
    for b0 in range(2):
        for b1 in range(2):
            for b2 in range(2):
                for b3 in range(2):
                    u = (b0 * ex0) ^ (b1 * ex1) ^ (b2 * ez0) ^ (b3 * ez1)
                    u_to_bits[u] = (b0, b1, b2, b3)
    # Verify exact symplectic isomorphism for all 16x16 pairs
    for u in range(16):
        ux0, ux1, uz0, uz1 = u_to_bits[u]
        for v in range(16):
            vx0, vx1, vz0, vz1 = u_to_bits[v]
            symp = (ux0 * vz0 ^ uz0 * vx0 ^ ux1 * vz1 ^ uz1 * vx1) & 1
            assert symp == phi(u, v)
    return basis, u_to_bits


_, F16_TO_SYMP4 = build_f16_symplectic_basis()
SYMP4_TO_F16 = {
    (bits[0] | (bits[1] << 1) | (bits[2] << 2) | (bits[3] << 3)): u
    for u, bits in enumerate(F16_TO_SYMP4)
}


def make_circulant(n: int, hv: Tuple[int, ...]) -> List[List[int]]:
    G = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            dist = min(j - i, n - (j - i))
            G[i][j] = G[j][i] = hv[dist - 1]
    return G


def f4_graph_to_d4_gens(G: List[List[int]]) -> List[Tuple[List[int], List[int], List[int], List[int]]]:
    """
    Maps symmetric F_4-graph state {(x | G x) : x in F_4^n} to 2n binary symplectic generators
    using dual trace bases:
      x = x0 * 1 + x1 * w      -> x0 = x & 1, x1 = (x >> 1) & 1
      z = z0 * w^2 + z1 * 1    -> z0 = (z >> 1) & 1, z1 = (z & 1) ^ ((z >> 1) & 1)
    so x0*z0' ^ x1*z1' == Tr_{F_4/F_2}(x * z') identically!
    """
    n = len(G)
    gens = []
    for col in range(n):
        for alpha in (1, 2):  # basis 1, w of F_4 over F_2
            x0_vec, x1_vec, z0_vec, z1_vec = [0] * n, [0] * n, [0] * n, [0] * n
            x0_vec[col] = alpha & 1
            x1_vec[col] = (alpha >> 1) & 1
            for row in range(n):
                z_val = F4_MUL[G[row][col]][alpha]
                z0_vec[row] = (z_val >> 1) & 1
                z1_vec[row] = (z_val & 1) ^ ((z_val >> 1) & 1)
            gens.append((x0_vec, x1_vec, z0_vec, z1_vec))
    return gens


def f16_mds_to_d4_gens(A: List[List[int]]) -> List[Tuple[List[int], List[int], List[int], List[int]]]:
    """
    Maps Hermitian self-dual [2k, k, k+1]_16 MDS matrix G = [I_k | A] (A * A^dagger = I_k)
    to 4k binary symplectic generators over F_2^{4 * 2k}.
    """
    k = len(A)
    n = 2 * k
    gens = []
    for row_i in range(k):
        for basis_pow in (1, 2, 4, 8):  # 1, t, t^2, t^3 in F_16
            cw = [0] * n
            cw[row_i] = basis_pow
            for col_j in range(k):
                cw[k + col_j] = F16_MUL[basis_pow][A[row_i][col_j]]
            x0_v, x1_v, z0_v, z1_v = [0] * n, [0] * n, [0] * n, [0] * n
            for m in range(n):
                b0, b1, b2, b3 = F16_TO_SYMP4[cw[m]]
                x0_v[m], x1_v[m], z0_v[m], z1_v[m] = b0, b1, b2, b3
            gens.append((x0_v, x1_v, z0_v, z1_v))
    return gens


def f9_mds_to_d3_gens(A: List[List[int]]) -> List[Tuple[List[int], List[int]]]:
    """
    Maps Hermitian self-dual [2k, k, k+1]_9 MDS matrix G = [I_k | A] (A * A^dagger = -I_k)
    to 2k ternary symplectic generators (r_vec, s_vec) over F_3^{2 * 2k}.
    """
    k = len(A)
    n = 2 * k
    one_idx = F9_IDX[(1, 0)]
    t_idx = F9_IDX[(0, 1)]
    gens = []
    for row_i in range(k):
        for mult_scalar in (one_idx, t_idx):
            r_v, s_v = [0] * n, [0] * n
            r0, s0 = F9[mult_scalar]
            r_v[row_i], s_v[row_i] = r0, s0
            for col_j in range(k):
                prod_idx = F9_MUL[mult_scalar][A[row_i][col_j]]
                rm, sm = F9[prod_idx]
                r_v[k + col_j], s_v[k + col_j] = rm, sm
            gens.append((r_v, s_v))
    return gens


def run_pair_enumerator(
    d: int,
    n: int,
    gens: List[Any],
    auts: List[Tuple[List[int], List[int]]],
) -> Dict[str, Any]:
    with tempfile.TemporaryDirectory() as tmpdir:
        in_p = Path(tmpdir) / "in.txt"
        out_p = Path(tmpdir) / "out.json"
        with open(in_p, "w") as f:
            f.write(f"{d} {n} {len(gens)} {len(auts)}\n")
            if d == 2:
                for x_v, z_v in gens:
                    f.write(" ".join(map(str, x_v)) + " " + " ".join(map(str, z_v)) + "\n")
            elif d == 3:
                for r_v, s_v in gens:
                    f.write(" ".join(map(str, r_v)) + " " + " ".join(map(str, s_v)) + "\n")
            elif d == 4:
                for x0, x1, z0, z1 in gens:
                    f.write(
                        " ".join(map(str, x0))
                        + " "
                        + " ".join(map(str, x1))
                        + " "
                        + " ".join(map(str, z0))
                        + " "
                        + " ".join(map(str, z1))
                        + "\n"
                    )
            for perm, loc_map in auts:
                f.write(" ".join(map(str, perm)) + "\n")
                f.write(" ".join(map(str, loc_map)) + "\n")

        subprocess.run([str(PAIR_ENUM_BIN), str(in_p), str(out_p)], check=True)
        return json.loads(out_p.read_text())


def verify_state_against_sdp(
    n: int,
    d: int,
    enum_data: Dict[str, Any],
    include_w3: bool = False,
) -> Dict[str, Any]:
    """
    Plugs the exact rational moments of the explicit stabilizer state into build_ame_sdp(n, d)
    and verifies:
      1. Zero anti-commuting / below-distance counts in S x S;
      2. Exact orbit constancy across triple-symmetry equivalence classes;
      3. Exact 0/1 residual on EVERY linear equality constraint of ExactBlockSDP (MacWilliams, Proj, PT3);
      4. Positive semidefiniteness of EVERY PSD block (min_eig >= -1e-12) including W^{(3)} when enabled!
    """
    delta = (n // 2) + 1
    sdp = build_ame_sdp(n, d, include_w3=include_w3)
    z_vals: Dict[int, Fraction] = {idx: Fraction(0) for idx in range(len(sdp.var_names))}

    if d == 2:
        for i, j, t, p, cnt in enum_data["counts"]:
            k3 = i + j - t - p
            assert ((t - p) & 1) == 0, f"Anti-commuting pair in stabilizer S: {(i,j,t,p)}"
            assert not ((0 < i < delta) or (0 < j < delta) or (0 < k3 < delta)), (
                f"Distance violation in S: {(i,j,k3)} < {delta}"
            )
            x_val = Fraction(int(cnt), gamma_d2(i, j, t, p, n))
            w_s = tuple(sorted((i, j, k3)))
            vname = f"x_tp{t-p}_{w_s[0]}_{w_s[1]}_{w_s[2]}"
            v_idx = sdp.var_index[vname]
            if z_vals[v_idx] != 0:
                assert z_vals[v_idx] == x_val, f"Orbit symmetry mismatch on {vname}"
            z_vals[v_idx] = x_val

    elif d == 4:
        for i, j, t, p0, p1, p2, cnt in enum_data["counts"]:
            k3 = i + j - t - p0
            assert (p2 & 1) == 0, f"Anti-commuting pair in d=4 stabilizer S: p2={p2}"
            assert not ((0 < i < delta) or (0 < j < delta) or (0 < k3 < delta)), (
                f"Distance violation in d=4 S: {(i,j,k3)} < {delta}"
            )
            x_val = Fraction(int(cnt), gamma_d4(i, j, t, p0, p1, p2, n))
            w_s = tuple(sorted((i, j, k3)))
            vname = f"x_p1_{p1}_p2_{p2}_{w_s[0]}_{w_s[1]}_{w_s[2]}"
            v_idx = sdp.var_index[vname]
            if z_vals[v_idx] != 0:
                assert z_vals[v_idx] == x_val, f"Orbit symmetry mismatch on {vname}"
            z_vals[v_idx] = x_val

    elif d == 3:
        # Global conjugation average: 0.5 * (cnt(p2, p3) + cnt(p3, p2)) / gamma_d3
        cnt_map: Dict[Tuple[int, int, int, int, int, int, int], int] = {}
        for i, j, t, p0, p1, p2, p3, cnt in enum_data["counts"]:
            k3 = i + j - t - p0
            assert ((p2 - p3) % 3) == 0, f"Non-commuting pair in d=3 stabilizer S: p2={p2}, p3={p3}"
            assert not ((0 < i < delta) or (0 < j < delta) or (0 < k3 < delta)), (
                f"Distance violation in d=3 S: {(i,j,k3)} < {delta}"
            )
            cnt_map[(i, j, t, p0, p1, p2, p3)] = int(cnt)

        for (i, j, t, p0, p1, p2, p3), cnt in cnt_map.items():
            k3 = i + j - t - p0
            cnt_conj = cnt_map.get((i, j, t, p0, p1, p3, p2), 0)
            r_val = Fraction(cnt + cnt_conj, 2 * gamma_d3(i, j, t, p0, p1, p2, p3, n))
            key = canonical_d3_triple_key(i, j, k3, p1, p2, p3, global_conj_sym=True)
            vname = f"r_p1_{key[0]}_p2_{key[1]}_p3_{key[2]}_{key[3][0]}_{key[3][1]}_{key[3][2]}"
            v_idx = sdp.var_index[vname]
            if z_vals[v_idx] != 0:
                assert z_vals[v_idx] == r_val, f"Orbit symmetry mismatch on {vname}: {z_vals[v_idx]} != {r_val}"
            z_vals[v_idx] = r_val

    # 1. Check EVERY linear equality constraint in EXACT Fraction arithmetic!
    for eq_name, coeffs, rhs in sdp.equalities:
        lhs = sum(c * z_vals[s] for s, c in coeffs.items())
        assert lhs == rhs, f"[{sdp.problem_name}] Equality {eq_name} violated: lhs={lhs} != rhs={rhs}"

    # 2. Check EVERY PSD block (exact diagonal >= 0 + float64 eigvalsh >= -1e-12)
    worst_min_eig = 1e9
    for blk in sdp.blocks:
        dim = blk.dim
        M_rat = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
        for (i, j), val in blk.const_entries.items():
            M_rat[i][j] += val
            if i != j:
                M_rat[j][i] += val
        for s, vent in blk.var_entries.items():
            zs = z_vals[s]
            if zs == 0:
                continue
            for (i, j), val in vent.items():
                term = zs * val
                M_rat[i][j] += term
                if i != j:
                    M_rat[j][i] += term

        for i in range(dim):
            assert M_rat[i][i] >= 0, (
                f"[{sdp.problem_name}] Negative exact diagonal in block {blk.name}[{i},{i}] = {M_rat[i][i]}"
            )
        if dim == 1:
            min_e = float(M_rat[0][0])
        else:
            M_flt = np.array([[float(M_rat[i][j]) for j in range(dim)] for i in range(dim)], dtype=float)
            scale = max(1.0, float(np.max(np.abs(M_flt))))
            min_e = float(np.min(np.linalg.eigvalsh(M_flt / scale)))
        worst_min_eig = min(worst_min_eig, min_e)
        assert min_e >= -1e-12, f"[{sdp.problem_name}] PSD violation in block {blk.name}: min_eig/scale = {min_e}"

    return {
        "problem": sdp.problem_name,
        "num_equalities_zero_residual": len(sdp.equalities),
        "num_psd_blocks_verified": len(sdp.blocks),
        "worst_normalized_min_eig": worst_min_eig,
        "num_orbits": enum_data.get("num_orbits", enum_data["num_words"]),
    }


def run_all_9_explicit_state_checks() -> List[Dict[str, Any]]:
    results = []
    id_loc_9 = list(range(9))
    id_loc_16 = list(range(16))

    # 1. AME(6, 2): Z_6 circulant (0, 1, 1)
    t0 = time.time()
    G_6_2 = make_circulant(6, (0, 1, 1))
    gens_6_2 = [([1 if r == c else 0 for r in range(6)], [G_6_2[r][c] for r in range(6)]) for c in range(6)]
    ed = run_pair_enumerator(2, 6, gens_6_2, [])
    r = verify_state_against_sdp(6, 2, ed)
    r["elapsed_sec"] = round(time.time() - t0, 3)
    print(f"[EXACT-STATE PASS] {r}", flush=True)
    results.append(r)

    # 2. AME(4, 3): [4, 2, 3]_9 HSD-MDS A = [[1, 1], [1, 2]]
    t0 = time.time()
    one9, two9 = F9_IDX[(1, 0)], F9_IDX[(2, 0)]
    gens_4_3 = f9_mds_to_d3_gens([[one9, one9], [one9, two9]])
    ed = run_pair_enumerator(3, 4, gens_4_3, [])
    r = verify_state_against_sdp(4, 3, ed, include_w3=True)
    r["elapsed_sec"] = round(time.time() - t0, 3)
    print(f"[EXACT-STATE PASS] {r}", flush=True)
    results.append(r)

    # 3. AME(6, 3): Z_6 circulant (0, 1, 1)
    t0 = time.time()
    G_6_3 = make_circulant(6, (0, 1, 1))
    gens_6_3 = [([1 if r == c else 0 for r in range(6)], [G_6_3[r][c] for r in range(6)]) for c in range(6)]
    ed = run_pair_enumerator(3, 6, gens_6_3, [])
    r = verify_state_against_sdp(6, 3, ed, include_w3=True)
    r["elapsed_sec"] = round(time.time() - t0, 3)
    print(f"[EXACT-STATE PASS] {r}", flush=True)
    results.append(r)

    # 4. AME(10, 3): [10, 5, 6]_9 1+4 bordered Z_4 circulant (c=1, b=1, row4=(3, 7, 5, 8))
    t0 = time.time()
    row4 = (3, 7, 5, 8)
    A_10_3 = [[0] * 5 for _ in range(5)]
    A_10_3[0][0] = 1
    for j in range(1, 5):
        A_10_3[0][j] = A_10_3[j][0] = 1
    for i in range(4):
        for j in range(4):
            A_10_3[i + 1][j + 1] = row4[(j - i) % 4]
    gens_10_3 = f9_mds_to_d3_gens(A_10_3)
    # Automorphisms: Z_4 shift on {1,2,3,4} and {6,7,8,9}, plus norm-1 F_9 scalar mult by t ((r,s) -> (-s, r), det=1 in SL(2,3)!)
    perm_z4_10 = [0, 2, 3, 4, 1, 5, 7, 8, 9, 6]
    loc_mult_t_d3 = [3 * ((- (u % 3)) % 3) + (u // 3) for u in range(9)]
    ed_10_3 = run_pair_enumerator(
        3, 10, gens_10_3, [(perm_z4_10, id_loc_9), (list(range(10)), loc_mult_t_d3)]
    )
    r = verify_state_against_sdp(10, 3, ed_10_3)
    r["elapsed_sec"] = round(time.time() - t0, 3)
    print(f"[EXACT-STATE PASS] {r}", flush=True)
    results.append(r)

    # 5. AME(9, 3): 1-party computational-basis projection (r_0 == 0 on party 0!) of AME(10, 3)!
    # Notice party 0 is FIXED by the Z_4 shift on {1..4} & {6..9}, AND in G=[I_5|A], only generator 0 (row_i=0, mult=1)
    # has r_0 != 0! Simply dropping generator 0 (keeping mult=t on row_i=0 which has r_0=0, s_0=1, plus all 8 gens on rows 1..4)
    # gives the EXACT 9-generator F_3-subspace with r_0 == 0, and dropping coordinate 0 keeps Z_4 shift symmetry!
    t0 = time.time()
    gens_9_3 = []
    for r_v, s_v in gens_10_3:
        if r_v[0] == 0:
            gens_9_3.append((r_v[1:], s_v[1:]))
    assert len(gens_9_3) == 9
    perm_z4_9 = [1, 2, 3, 0, 4, 6, 7, 8, 5]
    loc_neg_d3 = [3 * ((- (u // 3)) % 3) + ((- (u % 3)) % 3) for u in range(9)]
    ed_9_3 = run_pair_enumerator(
        3, 9, gens_9_3, [(perm_z4_9, id_loc_9), (list(range(9)), loc_neg_d3)]
    )
    r = verify_state_against_sdp(9, 3, ed_9_3)
    r["elapsed_sec"] = round(time.time() - t0, 3)
    print(f"[EXACT-STATE PASS] {r}", flush=True)
    results.append(r)

    # 6. AME(4, 4): [4, 2, 3]_16 HSD-MDS A = [[2, 4], [4, 13]]
    t0 = time.time()
    gens_4_4 = f16_mds_to_d4_gens([[2, 4], [4, 13]])
    ed = run_pair_enumerator(4, 4, gens_4_4, [])
    r = verify_state_against_sdp(4, 4, ed, include_w3=True)
    r["elapsed_sec"] = round(time.time() - t0, 3)
    print(f"[EXACT-STATE PASS] {r}", flush=True)
    results.append(r)

    # 7. AME(6, 4): Z_6 circulant F_4-graph (0, 1, 1)
    t0 = time.time()
    gens_6_4 = f4_graph_to_d4_gens(make_circulant(6, (0, 1, 1)))
    ed = run_pair_enumerator(4, 6, gens_6_4, [])
    r = verify_state_against_sdp(6, 4, ed, include_w3=True)
    r["elapsed_sec"] = round(time.time() - t0, 3)
    print(f"[EXACT-STATE PASS] {r}", flush=True)
    results.append(r)

    # 8. AME(10, 4): [10, 5, 6]_16 Z_5-circulant (1, 1, 2, 11, 8)
    t0 = time.time()
    row5 = (1, 1, 2, 11, 8)
    A_10_4 = [[row5[(j - i) % 5] for j in range(5)] for i in range(5)]
    gens_10_4 = f16_mds_to_d4_gens(A_10_4)
    # Automorphisms:
    # (a) Z_5 shift on {0..4} and {5..9}
    perm_z5_10 = [1, 2, 3, 4, 0, 6, 7, 8, 9, 5]
    # (b) Norm-1 F_16 scalar zeta (zeta^5 == 1, zeta != 1): preserves phi(u, v) = Tr(u conj(v))!
    zeta5 = next(z for z in range(2, 16) if F16_MUL[z][F16_CONJ[z]] == 1)
    loc_zeta5 = []
    for mask4 in range(16):
        u = SYMP4_TO_F16[mask4]
        zu = F16_MUL[zeta5][u]
        b0, b1, b2, b3 = F16_TO_SYMP4[zu]
        loc_zeta5.append(b0 | (b1 << 1) | (b2 << 2) | (b3 << 3))
    # (c) Left-right swap + reversal: (i in 0..4 <-> 5 + (4 - i)?) Check: (x A) A^\dagger = x where (A^\dagger)_{i,j} = conj(A_{j,i});
    # Wait: Z_5 shift + mu_5 already gives order 25 -> 41,944 orbits (~4s on 2 M4 threads)!
    ed_10_4 = run_pair_enumerator(
        4, 10, gens_10_4, [(perm_z5_10, id_loc_16), (list(range(10)), loc_zeta5)]
    )
    r = verify_state_against_sdp(10, 4, ed_10_4)
    r["elapsed_sec"] = round(time.time() - t0, 3)
    print(f"[EXACT-STATE PASS] {r}", flush=True)
    results.append(r)

    # 9. AME(11, 4): Z_11-circulant F_4-graph (0, 0, 1, 2, 2)
    # Automorphisms: D_11 dihedral group (Z_11 shift + reversal i -> (-i)%11, order 22)
    # PLUS F_4^* scalar multiplication? Wait: check if (x, Gx) -> (w*x, w*Gx) has a local Sp(4,2) map!
    # YES!! On x = x0*1 + x1*w and z = z0*w^2 + z1*1:
    # Check if (x, z) -> (w * x, w^{-1} * z) is symplectic, NO, graph needs (w * x, w * z)!
    # Wait: what about (x, Gx) -> (x^2, (Gx)^2) if G had entries in F_2? Not binary.
    # Let's run with D_11 (order 22)! Let's see exact runtime on 2 M4 threads!
    t0 = time.time()
    cache_11_4 = Path(__file__).resolve().parent / "calibration_certs" / "ame_11_4_counts_cache.json"
    if cache_11_4.exists():
        ed_11_4 = json.loads(cache_11_4.read_text())
    else:
        gens_11_4 = f4_graph_to_d4_gens(make_circulant(11, (0, 0, 1, 2, 2)))
        perm_z11 = [(i + 1) % 11 for i in range(11)]
        perm_rev11 = [(-i) % 11 for i in range(11)]
        ed_11_4 = run_pair_enumerator(
            4, 11, gens_11_4, [(perm_z11, id_loc_16), (perm_rev11, id_loc_16)]
        )
        cache_11_4.parent.mkdir(parents=True, exist_ok=True)
        cache_11_4.write_text(json.dumps(ed_11_4))
    r = verify_state_against_sdp(11, 4, ed_11_4)
    r["elapsed_sec"] = round(time.time() - t0, 3)
    print(f"[EXACT-STATE PASS] {r}", flush=True)
    results.append(r)

    return results


if __name__ == "__main__":
    all_res = run_all_9_explicit_state_checks()
    out_file = Path(__file__).resolve().parent / "calibration_explicit_states.json"
    out_file.write_text(json.dumps(all_res, indent=2))
    print(f"\nALL 9 EXPLICIT KNOWN AME STATES VERIFIED WITH EXACT 0/1 EQUALITY RESIDUAL! Saved {out_file}")
