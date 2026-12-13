#!/usr/bin/env python3
"""
Independent Clean-Room Verifier for General F_q Graph-State Certificates (fq_graph_state).

Zero shared code with compute/mds/, compute/mixed_phase/, compute/unitary4/, or compute/sdp/.
Verifies exact AME(n, q) graph-state certificates over any prime power q = p^e (both p=2 and odd p):
  1. Strict rejection of floating-point literals in JSON.
  2. SymPy verification that P(t) is monic irreducible of degree e over GF(p).
  3. Exact verification that the F_q / F_p trace bilinear form (a, b) -> Tr(a * b) is nondegenerate.
  4. Symmetry Gamma == Gamma^T in F_q^{n x n}, zero diagonal in char 2, and consistency with
     optional circulant_half / orbit_witnesses fields.
  5. Exhaustive exact F_q-rank check across ALL (n choose floor(n/2)) balanced cuts:
     rank_{F_q}(Gamma[T, A]) == floor(n/2).
  6. Optional cross-checks:
       - Binary F_2-additive graph cross-check when p == 2 (--binary-crosscheck)
       - Exact Z[zeta_p] dense partial trace cross-check for small q^n (--dense-crosscheck).
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np
import sympy as sp
from sympy.polys.domains import GF
from sympy.polys.polytools import Poly


def reject_float(s: str) -> Any:
    raise ValueError(f"Floating-point literal '{s}' strictly forbidden in fq_graph_state certificate")


class ExactFq:
    """Self-contained F_q = F_p[t] / (P(t)) exact field arithmetic."""

    def __init__(self, p: int, e: int, poly_coeffs: list[int] | None) -> None:
        if not sp.isprime(p):
            raise ValueError(f"p={p} must be prime")
        if e < 1:
            raise ValueError(f"e={e} must be >= 1")
        self.p = int(p)
        self.e = int(e)
        self.q = self.p ** self.e

        if self.e == 1:
            self.mod_coeffs = None
            self.zero = 0
            self.one = 1
        else:
            if poly_coeffs is None or len(poly_coeffs) != self.e + 1:
                raise ValueError(f"Expected irreducible polynomial of length {self.e + 1} for e={self.e}")
            t = sp.Symbol("t")
            expr = sum((int(c) % self.p) * (t ** i) for i, c in enumerate(poly_coeffs))
            sym_poly = Poly(expr, t, domain=GF(self.p))
            if sym_poly.degree() != self.e or int(sym_poly.LC()) != 1 or not sym_poly.is_irreducible:
                raise ValueError("Irreducible polynomial is not monic irreducible of degree e over GF(p)")
            self.mod_coeffs = [int(c) % self.p for c in poly_coeffs]
            self.zero = tuple([0] * self.e)
            self.one = tuple([1] + [0] * (self.e - 1))

        # Precompute lookup tables when q <= 256 for fast exhaustive cut verification
        self.use_tables = self.q <= 256
        self._elem_to_id: dict[Any, int] = {}
        self._id_to_elem: list[Any] = []
        self._add_tab: list[list[int]] = []
        self._sub_tab: list[list[int]] = []
        self._mul_tab: list[list[int]] = []
        self._inv_tab: list[int] = []

        # Trace vector on polynomial basis 1, t, ..., t^{e-1}
        self._trace_basis: list[int] = []
        if self.e == 1:
            self._trace_basis = [1]
        else:
            for r in range(self.e):
                elem = tuple(1 if i == r else 0 for i in range(self.e))
                tr = self.zero
                cur = elem
                for _ in range(self.e):
                    tr = self._add_raw(tr, cur)
                    cur = self._pow_raw(cur, self.p)
                if any(tr[i] != 0 for i in range(1, self.e)):
                    raise RuntimeError("Trace failed to land in F_p")
                self._trace_basis.append(tr[0])

            # Verify trace pairing B_{r,s} = Tr(t^r * t^s) has full F_p-rank e
            B_tr = [[0] * self.e for _ in range(self.e)]
            for r in range(self.e):
                er = tuple(1 if i == r else 0 for i in range(self.e))
                for s in range(self.e):
                    es = tuple(1 if i == s else 0 for i in range(self.e))
                    B_tr[r][s] = self.trace_fp(self._mul_raw(er, es))
            if self._fp_rank(B_tr) != self.e:
                raise RuntimeError("Trace bilinear form failed nondegeneracy check")

        if self.use_tables:
            self._build_tables()

    def _add_raw(self, a: Any, b: Any) -> Any:
        if self.e == 1:
            return (a + b) % self.p
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def _sub_raw(self, a: Any, b: Any) -> Any:
        if self.e == 1:
            return (a - b) % self.p
        return tuple((x - y) % self.p for x, y in zip(a, b))

    def _mul_raw(self, a: Any, b: Any) -> Any:
        if self.e == 1:
            return (a * b) % self.p
        p, e = self.p, self.e
        prod = [0] * (2 * e - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    prod[i + j] += ai * bj
        assert self.mod_coeffs is not None
        for k in range(2 * e - 2, e - 1, -1):
            ck = prod[k] % p
            if ck:
                for i in range(e):
                    prod[k - e + i] -= ck * self.mod_coeffs[i]
            prod[k] = 0
        return tuple(prod[i] % p for i in range(e))

    def _pow_raw(self, a: Any, exp: int) -> Any:
        res = self.one
        base = a
        e = exp
        while e > 0:
            if e & 1:
                res = self._mul_raw(res, base)
            base = self._mul_raw(base, base)
            e >>= 1
        return res

    def _fp_rank(self, M: list[list[int]]) -> int:
        p = self.p
        rows = len(M)
        cols = len(M[0]) if rows else 0
        A = [[x % p for x in r] for r in M]
        rk = 0
        for c in range(cols):
            piv = next((r for r in range(rk, rows) if A[r][c] != 0), -1)
            if piv == -1:
                continue
            A[rk], A[piv] = A[piv], A[rk]
            inv_p = pow(A[rk][c], p - 2, p)
            for j in range(c, cols):
                A[rk][j] = (A[rk][j] * inv_p) % p
            for r in range(rk + 1, rows):
                f = A[r][c]
                if f:
                    for j in range(c, cols):
                        A[r][j] = (A[r][j] - f * A[rk][j]) % p
            rk += 1
        return rk

    def trace_fp(self, a: Any) -> int:
        if self.e == 1:
            return int(a) % self.p
        return sum(ai * bi for ai, bi in zip(a, self._trace_basis)) % self.p

    def _int_to_elem(self, idx: int) -> Any:
        if self.e == 1:
            return idx % self.p
        coeffs = []
        v = idx
        for _ in range(self.e):
            coeffs.append(v % self.p)
            v //= self.p
        return tuple(coeffs)

    def _elem_to_int(self, el: Any) -> int:
        if self.e == 1:
            return int(el) % self.p
        idx = 0
        pow_p = 1
        for c in el:
            idx += int(c) * pow_p
            pow_p *= self.p
        return idx

    def _build_tables(self) -> None:
        self._id_to_elem = [self._int_to_elem(i) for i in range(self.q)]
        self._elem_to_id = {el: i for i, el in enumerate(self._id_to_elem)}
        q = self.q
        self._add_tab = [[0] * q for _ in range(q)]
        self._sub_tab = [[0] * q for _ in range(q)]
        self._mul_tab = [[0] * q for _ in range(q)]
        self._inv_tab = [0] * q
        for i, ei in enumerate(self._id_to_elem):
            for j, ej in enumerate(self._id_to_elem):
                self._add_tab[i][j] = self._elem_to_id[self._add_raw(ei, ej)]
                self._sub_tab[i][j] = self._elem_to_id[self._sub_raw(ei, ej)]
                m = self._elem_to_id[self._mul_raw(ei, ej)]
                self._mul_tab[i][j] = m
                if m == 1:
                    self._inv_tab[i] = j
        for i in range(1, q):
            if self._inv_tab[i] == 0:
                raise RuntimeError(f"Element {i} has no multiplicative inverse; field malformed")

    def parse_elem(self, raw: Any) -> int:
        """Normalize scalar integer [0..q-1] or coefficient list [a_0..a_{e-1}] into element id."""
        if isinstance(raw, bool):
            raise ValueError(f"Boolean {raw} invalid as F_q element")
        if isinstance(raw, int):
            if not (0 <= raw < self.q):
                raise ValueError(f"Scalar element {raw} out of range [0, {self.q})")
            return raw
        if isinstance(raw, list) and len(raw) == self.e:
            idx = 0
            pow_p = 1
            for c in raw:
                if isinstance(c, bool) or not isinstance(c, int) or not (0 <= c < self.p):
                    raise ValueError(f"Invalid F_p digit {c} in {raw}")
                idx += c * pow_p
                pow_p *= self.p
            return idx
        raise ValueError(f"Expected int in [0,{self.q}) or len-{self.e} list, got {raw}")

    def rank_submatrix_ids(self, mat: list[list[int]]) -> int:
        nrows = len(mat)
        ncols = len(mat[0]) if nrows else 0
        if self.use_tables:
            A = [row[:] for row in mat]
            mul_tab = self._mul_tab
            sub_tab = self._sub_tab
            inv_tab = self._inv_tab
            rk = 0
            for c in range(ncols):
                piv = -1
                for r in range(rk, nrows):
                    if A[r][c] != 0:
                        piv = r
                        break
                if piv == -1:
                    return rk  # full-column rank check fails early!
                if piv != rk:
                    A[rk], A[piv] = A[piv], A[rk]
                inv_p = inv_tab[A[rk][c]]
                row_rk = A[rk]
                if inv_p != 1:
                    mul_row = mul_tab[inv_p]
                    for j in range(c, ncols):
                        row_rk[j] = mul_row[row_rk[j]]
                for r in range(rk + 1, nrows):
                    f = A[r][c]
                    if f:
                        row_r = A[r]
                        mul_f = mul_tab[f]
                        for j in range(c, ncols):
                            row_r[j] = sub_tab[row_r[j]][mul_f[row_rk[j]]]
                rk += 1
            return rk

        # Large-q fallback without tables
        A_el = [[self._int_to_elem(v) for v in row] for row in mat]
        rk = 0
        for c in range(ncols):
            piv = -1
            for r in range(rk, nrows):
                if A_el[r][c] != self.zero:
                    piv = r
                    break
            if piv == -1:
                return rk
            if piv != rk:
                A_el[rk], A_el[piv] = A_el[piv], A_el[rk]
            inv_p = self._pow_raw(A_el[rk][c], self.q - 2)
            for j in range(c, ncols):
                A_el[rk][j] = self._mul_raw(A_el[rk][j], inv_p)
            for r in range(rk + 1, nrows):
                f = A_el[r][c]
                if f != self.zero:
                    for j in range(c, ncols):
                        A_el[r][j] = self._sub_raw(A_el[r][j], self._mul_raw(f, A_el[rk][j]))
            rk += 1
        return rk

    def matmul_ids(self, A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
        rA, cA, cB = len(A), len(A[0]), len(B[0])
        out = [[0] * cB for _ in range(rA)]
        if self.use_tables:
            add_tab, mul_tab = self._add_tab, self._mul_tab
            for i in range(rA):
                for l in range(cA):
                    ail = A[i][l]
                    if ail:
                        mul_a = mul_tab[ail]
                        for j in range(cB):
                            out[i][j] = add_tab[out[i][j]][mul_a[B[l][j]]]
        else:
            for i in range(rA):
                for j in range(cB):
                    acc = self.zero
                    for l in range(cA):
                        acc = self._add_raw(
                            acc, self._mul_raw(self._int_to_elem(A[i][l]), self._int_to_elem(B[l][j]))
                        )
                    out[i][j] = self._elem_to_int(acc)
        return out


def verify_binary_graph_equivalence(n: int, fq: ExactFq, Gamma: list[list[int]]) -> tuple[bool, str]:
    """
    When p == 2, build the exact (e*n) x (e*n) symmetric binary graph adjacency over F_2
    via B_{i*e+r, j*e+s} = Tr(Gamma_{ij} * t^r * t^s) and verify full F_2-rank e*k
    across ALL (n choose floor(n/2)) balanced cuts.
    """
    e = fq.e
    if fq.p != 2:
        return False, "Binary graph equivalence applies only in char 2"
    basis_elems = [fq._int_to_elem(1 if r == 0 else (fq.p ** r)) for r in range(e)]
    # Wait: basis vector t^r has id p^r! Let's compute exact trace matrix M_tr[id][r][s]
    tr_mat: list[list[list[int]]] = []
    for gid in range(fq.q):
        gel = fq._int_to_elem(gid)
        blk = [[0] * e for _ in range(e)]
        for r in range(e):
            er = tuple(1 if x == r else 0 for x in range(e)) if e > 1 else 1
            ge = fq._mul_raw(gel, er)
            for s in range(e):
                es = tuple(1 if x == s else 0 for x in range(e)) if e > 1 else 1
                blk[r][s] = fq.trace_fp(fq._mul_raw(ge, es))
        tr_mat.append(blk)

    N_bin = n * e
    adj_rows: list[list[int]] = [[0] * N_bin for _ in range(N_bin)]
    for i in range(n):
        for j in range(n):
            blk = tr_mat[Gamma[i][j]]
            for r in range(e):
                for s in range(e):
                    adj_rows[i * e + r][j * e + s] = blk[r][s]

    for x in range(N_bin):
        if adj_rows[x][x] != 0:
            return False, f"Induced binary graph has nonzero diagonal at {x}"
        for y in range(x + 1, N_bin):
            if adj_rows[x][y] != adj_rows[y][x]:
                return False, f"Induced binary graph not symmetric at ({x},{y})"

    k = n // 2
    target_rank = e * k
    cuts = 0
    for A in itertools.combinations(range(n), k):
        A_set = set(A)
        T = [x for x in range(n) if x not in A_set]
        pivots: dict[int, int] = {}
        for a in A:
            for r in range(e):
                col_mask = 0
                bit = 0
                col_idx = a * e + r
                for t in T:
                    for s in range(e):
                        if adj_rows[t * e + s][col_idx]:
                            col_mask |= (1 << bit)
                        bit += 1
                m = col_mask
                while m:
                    msb = m.bit_length() - 1
                    if msb in pivots:
                        m ^= pivots[msb]
                    else:
                        pivots[msb] = m
                        break
                else:
                    return False, f"Induced F_2 binary graph failed full rank {target_rank} on cut A={A}"
        assert len(pivots) == target_rank
        cuts += 1

    return True, f"Verified induced {N_bin}-qubit F_2 graph full rank {target_rank} across {cuts} cuts"


def dense_crosscheck_fq_graph(n: int, fq: ExactFq, Gamma: list[list[int]]) -> tuple[bool, str]:
    """
    Directly construct |psi_Gamma> in Z[zeta_p]^{q^n} and check rho_A == q^{|T|} I_{q^k}
    modulo Phi_p(zeta_p) across ALL (n choose floor(n/2)) balanced cuts.
    Practical for q^n <= 65536 (e.g., AME(4,4), AME(6,4), AME(4,3), AME(6,3), AME(5,5)).
    """
    q = fq.q
    p = fq.p
    total = q ** n
    if total > 65536:
        return False, f"State dimension {total} too large for dense Z[zeta_p] cross-check"

    k = n // 2
    t_len = n - k
    q_k = q ** k
    q_t = q ** t_len

    # Precompute trace of products Tr(Gamma[i][j] * a * b) for all (i,j) and a,b in 0..q-1
    tr_prod = [[[0] * q for _ in range(q)] for _ in range(q)]
    for gid in range(q):
        gel = fq._int_to_elem(gid)
        for a in range(q):
            ael = fq._int_to_elem(a)
            ga = fq._mul_raw(gel, ael)
            for b in range(q):
                tr_prod[gid][a][b] = fq.trace_fp(fq._mul_raw(ga, fq._int_to_elem(b)))

    exps = np.zeros(total, dtype=np.int64)
    all_x = list(itertools.product(range(q), repeat=n))
    for idx, xv in enumerate(all_x):
        s = 0
        for i in range(n):
            xi = xv[i]
            if xi:
                for j in range(i + 1, n):
                    xj = xv[j]
                    if xj and Gamma[i][j]:
                        s += tr_prod[Gamma[i][j]][xi][xj]
        exps[idx] = s % p

    pow_q = [q ** (n - 1 - pos) for pos in range(n)]
    cuts = 0
    for A in itertools.combinations(range(n), k):
        A_set = set(A)
        T = [x for x in range(n) if x not in A_set]
        a_offs = np.array(
            [sum(xv[m] * pow_q[A[m]] for m in range(k)) for xv in itertools.product(range(q), repeat=k)],
            dtype=np.int64,
        )[:, None]
        t_offs = np.array(
            [sum(xv[m] * pow_q[T[m]] for m in range(t_len)) for xv in itertools.product(range(q), repeat=t_len)],
            dtype=np.int64,
        )[None, :]
        M_exp = exps[a_offs + t_offs]  # shape (q^k, q^t)

        # Accumulate rho_A = sum_s C[s] * zeta_p^s, exact zero iff C[s] == C[0] after subtracting q^t I
        B_mats = [(M_exp == r).astype(np.int64) for r in range(p)]
        C_mats = [np.zeros((q_k, q_k), dtype=np.int64) for _ in range(p)]
        for r in range(p):
            Br = B_mats[r]
            for s in range(p):
                C_mats[s] += Br @ B_mats[(r - s) % p].T
        C_mats[0] -= q_t * np.eye(q_k, dtype=np.int64)
        for s in range(1, p):
            if not np.array_equal(C_mats[s], C_mats[0]):
                return False, f"Dense partial trace failed on cut A={A} at power s={s}"
        cuts += 1

    return True, f"Dense exact Z[zeta_{p}] partial trace verified across all {cuts} cuts"


def verify_certificate(
    path: Path,
    run_binary: bool = False,
    run_dense: bool = False,
) -> tuple[bool, dict[str, Any]]:
    t0 = time.perf_counter()
    raw_text = path.read_text()
    data = json.loads(raw_text, parse_float=reject_float)

    ctype = data.get("type") or data.get("cert_type") or data.get("certificate_type")
    if ctype != "fq_graph_state":
        return False, {"error": f"Expected type fq_graph_state, got {ctype}"}

    n = int(data["n"])
    if n < 2:
        return False, {"error": f"Invalid n={n}"}
    k = int(data.get("k", n // 2))
    if k != n // 2:
        return False, {"error": f"Expected balanced k=floor(n/2)={n // 2}, got {k}"}

    if "p" in data and "e" in data:
        p = int(data["p"])
        e = int(data["e"])
        q = int(data.get("q", data.get("d", p ** e)))
        d = int(data.get("d", q))
    else:
        q = int(data.get("q", data["d"]))
        d = int(data.get("d", q))
        factors = sp.factorint(q)
        if len(factors) != 1:
            return False, {"error": f"q={q} is not a prime power"}
        p, e = next(iter(factors.items()))

    if p ** e != q or d != q:
        return False, {"error": f"Parameter mismatch: p={p}, e={e}, q={q}, d={d}"}

    poly_coeffs = data.get("irreducible_poly") or data.get("irred_poly")
    fq = ExactFq(p, e, poly_coeffs)

    # Load Gamma matrix (or reconstruct from circulant_row / circulant_half and cross-check if both present)
    Gamma_raw = data.get("full_gamma") or data.get("Gamma") or data.get("gamma") or data.get("G")
    if Gamma_raw is not None:
        if len(Gamma_raw) != n or any(len(row) != n for row in Gamma_raw):
            return False, {"error": f"Gamma matrix must be {n}x{n}"}
        Gamma = [[fq.parse_elem(val) for val in row] for row in Gamma_raw]
    elif "circulant_row" in data:
        row0 = [fq.parse_elem(val) for val in data["circulant_row"]]
        if len(row0) != n:
            return False, {"error": f"circulant_row length {len(row0)} != {n}"}
        Gamma = [[row0[(j - i) % n] for j in range(n)] for i in range(n)]
    elif "circulant_half" in data:
        half = [fq.parse_elem(val) for val in data["circulant_half"]]
        if n % 2 == 1 and len(half) == (n - 1) // 2:
            row0 = [0] + half + list(reversed(half))
        elif n % 2 == 0 and len(half) == n // 2:
            row0 = [0] + half + list(reversed(half[:-1]))
        else:
            return False, {"error": f"Invalid circulant_half length {len(half)} for n={n}"}
        Gamma = [[row0[(j - i) % n] for j in range(n)] for i in range(n)]
    else:
        return False, {"error": "Missing Gamma / full_gamma / circulant_row / circulant_half"}

    # Consistency check against circulant_half if both full Gamma and circulant_half are supplied
    if Gamma_raw is not None and "circulant_half" in data:
        half = [fq.parse_elem(val) for val in data["circulant_half"]]
        expected_row = (
            [0] + half + list(reversed(half))
            if (n % 2 == 1 and len(half) == (n - 1) // 2)
            else ([0] + half + list(reversed(half[:-1])) if n % 2 == 0 and len(half) == n // 2 else None)
        )
        if expected_row is None:
            return False, {"error": f"Invalid circulant_half length {len(half)} for n={n}"}
        for i in range(n):
            for j in range(n):
                if Gamma[i][j] != expected_row[(j - i) % n]:
                    return False, {"error": f"Gamma[{i}][{j}] != circulant row at lag {(j-i)%n}"}

    if Gamma_raw is not None and "circulant_first_row" in data:
        row0 = [fq.parse_elem(val) for val in data["circulant_first_row"]]
        if len(row0) != n:
            return False, {"error": f"circulant_first_row length {len(row0)} != {n}"}
        for i in range(n):
            for j in range(n):
                if Gamma[i][j] != row0[(j - i) % n]:
                    return False, {"error": f"Gamma[{i}][{j}] != circulant_first_row[{(j-i)%n}]"}

    # Verify symmetry and zero diagonal (mandatory in p==2)
    for i in range(n):
        if p == 2 and Gamma[i][i] != 0:
            return False, {"error": f"Characteristic-2 graph requires zero diagonal, got Gamma[{i}][{i}]={Gamma[i][i]}"}
        for j in range(i + 1, n):
            if Gamma[i][j] != Gamma[j][i]:
                return False, {"error": f"Gamma not symmetric at ({i},{j}): {Gamma[i][j]} vs {Gamma[j][i]}"}

    if "total_balanced_cuts" in data and int(data["total_balanced_cuts"]) != int(sp.binomial(n, k)):
        return False, {"error": f"total_balanced_cuts={data['total_balanced_cuts']} != binom({n},{k})"}

    # Optional explicit orbit witness check (V * Gamma[S, A] == I_k)
    orbit_witnesses = data.get("orbit_witnesses") or data.get("cut_orbits") or data.get("witnesses")
    if "num_cut_orbits" in data and orbit_witnesses is not None:
        if int(data["num_cut_orbits"]) != len(orbit_witnesses):
            return False, {"error": f"num_cut_orbits={data['num_cut_orbits']} != len(cut_orbits)={len(orbit_witnesses)}"}
    orbits_checked = 0
    if orbit_witnesses is not None:
        ident_k = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
        for idx, ow in enumerate(orbit_witnesses):
            A_w = [int(x) for x in ow["A"]]
            S_w = [int(x) for x in ow["S"]]
            V_w = [[fq.parse_elem(v) for v in row] for row in ow["V"]]
            if len(A_w) != k or len(S_w) != k or len(set(A_w)) != k or len(set(S_w)) != k:
                return False, {"error": f"Orbit witness {idx}: invalid A/S lengths"}
            if not all(0 <= x < n for x in A_w) or not all(0 <= x < n for x in S_w):
                return False, {"error": f"Orbit witness {idx}: A/S vertex out of range [0, {n})"}
            if set(A_w) & set(S_w):
                return False, {"error": f"Orbit witness {idx}: A and S intersect"}
            if "T" in ow:
                T_w = [int(x) for x in ow["T"]]
                if len(T_w) != n - k or sorted(A_w + T_w) != list(range(n)) or not set(S_w).issubset(T_w):
                    return False, {"error": f"Orbit witness {idx}: invalid T subset"}
            if len(V_w) != k or any(len(r) != k for r in V_w):
                return False, {"error": f"Orbit witness {idx}: V must be {k}x{k}"}
            G_SA = [[Gamma[s][a] for a in A_w] for s in S_w]
            if fq.matmul_ids(V_w, G_SA) != ident_k:
                return False, {"error": f"Orbit witness {idx}: V * Gamma[S, A] != I_{k}"}
            orbits_checked += 1

    # Exhaustive verification of ALL (n choose k) balanced cuts!
    cuts_checked = 0
    for A in itertools.combinations(range(n), k):
        A_set = set(A)
        T = [x for x in range(n) if x not in A_set]
        M = [[Gamma[t][a] for a in A] for t in T]
        rk = fq.rank_submatrix_ids(M)
        if rk != k:
            return False, {"error": f"Balanced cut A={A} failed full F_{q}-rank: got {rk} < {k}"}
        cuts_checked += 1

    bin_msg = "Not requested"
    if run_binary:
        if p != 2:
            return False, {"error": "--binary-crosscheck is only applicable when p == 2"}
        ok_bin, bin_msg = verify_binary_graph_equivalence(n, fq, Gamma)
        if not ok_bin:
            return False, {"error": bin_msg}

    dense_msg = "Not requested"
    if run_dense:
        ok_d, dense_msg = dense_crosscheck_fq_graph(n, fq, Gamma)
        if not ok_d:
            return False, {"error": dense_msg}

    elapsed = time.perf_counter() - t0
    return True, {
        "status": "PASS",
        "type": "fq_graph_state",
        "n": n,
        "d": d,
        "p": p,
        "e": e,
        "q": q,
        "k": k,
        "cuts_checked": cuts_checked,
        "orbit_witnesses_checked": orbits_checked,
        "binary_crosscheck": bin_msg,
        "dense_crosscheck": dense_msg,
        "elapsed_sec": round(elapsed, 4),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Clean-room verifier for fq_graph_state AME certificates")
    parser.add_argument("cert_path", type=Path)
    parser.add_argument("--binary-crosscheck", action="store_true", help="Cross-check induced F_2 binary graph rank (p=2)")
    parser.add_argument("--dense-crosscheck", action="store_true", help="Cross-check full q^n Z[zeta_p] partial trace (small q^n)")
    args = parser.parse_args()

    ok, info = verify_certificate(args.cert_path, run_binary=args.binary_crosscheck, run_dense=args.dense_crosscheck)
    print(json.dumps(info, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
