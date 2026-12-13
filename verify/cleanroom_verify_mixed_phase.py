#!/usr/bin/env python3
"""
Independent Clean-Room Verifier for Type C Certificates (mixed_phase_kitamura).

Zero shared code with compute/mixed_phase/.
Verifies exact Pandya (arXiv:2612.00509, Prop. 2) two-step character cancellation
over odd prime-power finite fields F_q (d = 2q, q = p^e) for quadratic phase
(G, H, B, C), AND full exact cyclotomic Z[zeta_p] verification when cubic Boolean
phase G3 is present (iterating over all (x_A, x'_A) pairs, NOT merely beta!).
Also supports --dense-crosscheck for small N (e.g., AME(5,6), AME(7,6)).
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


class FqField:
    """Self-contained F_q = F_p[t]/(P(t)) exact arithmetic."""

    def __init__(self, p: int, e: int, poly_coeffs: list[int] | None = None) -> None:
        if not sp.isprime(p) or p % 2 == 0:
            raise ValueError(f"q must be an odd prime power, got p={p}")
        self.p = int(p)
        self.e = int(e)
        self.q = self.p ** self.e

        if self.e == 1:
            self.mod_coeffs = None
            self.zero = 0
            self.one = 1
        else:
            if poly_coeffs is None or len(poly_coeffs) != self.e + 1:
                raise ValueError(f"Expected irreducible_poly of length {self.e + 1} for e={self.e}")
            t = sp.Symbol("t")
            expr = sum((int(c) % self.p) * (t ** i) for i, c in enumerate(poly_coeffs))
            sym_poly = Poly(expr, t, domain=GF(self.p))
            if sym_poly.degree() != self.e or int(sym_poly.LC()) != 1 or not sym_poly.is_irreducible:
                raise ValueError("irreducible_poly is not monic irreducible of degree e over GF(p)")
            self.mod_coeffs = [int(c) % self.p for c in poly_coeffs]
            self.zero = tuple([0] * self.e)
            self.one = tuple([1] + [0] * (self.e - 1))

        # Precompute F_q -> F_p absolute trace Tr_{F_q / F_p}(x) = sum_{r=0}^{e-1} x^{p^r}
        self._trace_basis: list[int] | None = None
        if self.e > 1:
            self._trace_basis = []
            for r in range(self.e):
                elem = tuple(1 if i == r else 0 for i in range(self.e))
                tr = self.zero
                cur = elem
                for _ in range(self.e):
                    tr = self.add(tr, cur)
                    cur = self.pow(cur, self.p)
                # Trace must land in prime subfield F_p (constant term only)
                if any(tr[i] != 0 for i in range(1, self.e)):
                    raise RuntimeError("Trace did not land in prime subfield")
                self._trace_basis.append(tr[0])

    def norm_elem(self, x: Any) -> Any:
        if self.e == 1:
            if isinstance(x, list):
                if len(x) != 1:
                    raise ValueError(f"Expected scalar or len-1 list for e=1, got {x}")
                x = x[0]
            return int(x) % self.p
        if isinstance(x, int):
            # Allow integer prime-subfield shorthand or reject non-canonical?
            # Support canonical list of length e, or scalar 0/1/-1 in F_p
            return tuple([x % self.p] + [0] * (self.e - 1))
        if len(x) != self.e:
            raise ValueError(f"Expected length-{self.e} vector for F_q element, got {x}")
        return tuple(int(c) % self.p for c in x)

    def add(self, a: Any, b: Any) -> Any:
        if self.e == 1:
            return (a + b) % self.p
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def sub(self, a: Any, b: Any) -> Any:
        if self.e == 1:
            return (a - b) % self.p
        return tuple((x - y) % self.p for x, y in zip(a, b))

    def neg(self, a: Any) -> Any:
        if self.e == 1:
            return (-a) % self.p
        return tuple((-x) % self.p for x in a)

    def mul(self, a: Any, b: Any) -> Any:
        if self.e == 1:
            return (a * b) % self.p
        p = self.p
        e = self.e
        prod = [0] * (2 * e - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    prod[i + j] += ai * bj
        mod_c = self.mod_coeffs
        assert mod_c is not None
        for k in range(2 * e - 2, e - 1, -1):
            ck = prod[k] % p
            if ck:
                for i in range(e):
                    prod[k - e + i] -= ck * mod_c[i]
            prod[k] = 0
        return tuple(prod[i] % p for i in range(e))

    def pow(self, a: Any, exp: int) -> Any:
        res = self.one
        base = a
        e = exp
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a: Any) -> Any:
        if a == self.zero:
            raise ZeroDivisionError("Zero inverse in F_q")
        return self.pow(a, self.q - 2)

    def trace_fp(self, a: Any) -> int:
        if self.e == 1:
            return int(a) % self.p
        assert self._trace_basis is not None
        return sum(ai * bi for ai, bi in zip(a, self._trace_basis)) % self.p

    def from_int_sign(self, s: int) -> Any:
        """Map -1, 0, +1 into F_q."""
        v = s % self.p
        if self.e == 1:
            return v
        return tuple([v] + [0] * (self.e - 1))

    def rref_with_transform(self, M: list[list[Any]]) -> tuple[int, list[list[Any]]]:
        """
        Compute row-reduction matrix R such that R * M is in RREF (upper-triangularized).
        Returns (rank, R).
        """
        rows = len(M)
        cols = len(M[0])
        work = [r[:] for r in M]
        R = [[self.one if i == j else self.zero for j in range(rows)] for i in range(rows)]
        rank = 0
        for c in range(cols):
            piv = -1
            for r in range(rank, rows):
                if work[r][c] != self.zero:
                    piv = r
                    break
            if piv == -1:
                continue
            if piv != rank:
                work[rank], work[piv] = work[piv], work[rank]
                R[rank], R[piv] = R[piv], R[rank]
            inv_p = self.inv(work[rank][c])
            for j in range(cols):
                work[rank][j] = self.mul(work[rank][j], inv_p)
            for j in range(rows):
                R[rank][j] = self.mul(R[rank][j], inv_p)
            for r in range(rows):
                if r == rank or work[r][c] == self.zero:
                    continue
                factor = work[r][c]
                for j in range(cols):
                    work[r][j] = self.sub(work[r][j], self.mul(factor, work[rank][j]))
                for j in range(rows):
                    R[r][j] = self.sub(R[r][j], self.mul(factor, R[rank][j]))
            rank += 1
        return rank, R


def is_zero_cyclotomic(coeffs_mod_p: list[int], p: int) -> bool:
    """
    Check if sum_{r=0}^{p-1} coeffs[r] * zeta_p^r == 0 in Z[zeta_p].
    Since p is prime, Phi_p(z) = 1 + z + ... + z^{p-1} is irreducible, so the sum
    is zero in Z[zeta_p] if and only if all coefficients are equal!
    """
    c0 = coeffs_mod_p[0]
    return all(c == c0 for c in coeffs_mod_p)


def dense_crosscheck(
    N: int,
    fq: FqField,
    G: list[list[int]],
    H: list[list[Any]],
    B: list[list[Any]],
    C: list[list[Any]],
    g3_triples: list[tuple[int, int, int]],
) -> tuple[bool, str]:
    """
    Directly construct the exact unnormalized vector psi(x, y) in Z[zeta_p]
    for all (2q)^N basis states and verify every balanced cut partial trace == (2q)^|T| * I
    modulo Phi_p(zeta_p). Only practical for small N (e.g. (2q)^N <= 200000).
    """
    p = fq.p
    q = fq.q
    d = 2 * q
    total = d ** N
    if total > 350000:
        return False, f"State dimension {total} too large for dense cross-check"

    # Enumerate F_q elements
    if fq.e == 1:
        fq_elems = list(range(q))
    else:
        fq_elems = [tuple(c) for c in itertools.product(range(p), repeat=fq.e)]
    elem_to_idx = {el: i for i, el in enumerate(fq_elems)}

    # Build exact phase exponents: sign bit s(x) in {0, 1}, and Z_p exponent t(x, y) in {0..p-1}
    # Index basis state by (x_int in 0..2^N-1, y_tuple in [0..q-1]^N)
    # Wait: store phase as (sign in {+1, -1}, exp in 0..p-1) in array indexed by x_int * q^N + y_int
    qN = q ** N
    signs = [1] * ((1 << N) * qN)
    exps = [0] * ((1 << N) * qN)

    # Precompute f_G(x) and f_H(x) for all x in 0..2^N-1
    fG = [0] * (1 << N)
    fH = [fq.zero] * (1 << N)
    for x in range(1 << N):
        bits = [(x >> i) & 1 for i in range(N)]
        sg = 0
        sh = fq.zero
        for i in range(N):
            if not bits[i]:
                continue
            for j in range(i + 1, N):
                if bits[j]:
                    sg ^= G[i][j]
                    sh = fq.add(sh, H[i][j])
        for i, j, k in g3_triples:
            if bits[i] and bits[j] and bits[k]:
                sg ^= 1
        fG[x] = sg
        fH[x] = sh

    # Precompute f_C(y) and B*y for all y in [0..q-1]^N
    y_list = list(itertools.product(range(q), repeat=N))
    fC = [fq.zero] * qN
    By_list = [[fq.zero] * N for _ in range(qN)]
    for y_idx, y_tup in enumerate(y_list):
        yv = [fq_elems[v] for v in y_tup]
        sc = fq.zero
        for i in range(N):
            for j in range(i + 1, N):
                sc = fq.add(sc, fq.mul(C[i][j], fq.mul(yv[i], yv[j])))
            bi = fq.zero
            for j in range(N):
                bi = fq.add(bi, fq.mul(B[i][j], yv[j]))
            By_list[y_idx][i] = bi
        fC[y_idx] = sc

    for x in range(1 << N):
        bits = [(x >> i) & 1 for i in range(N)]
        sgn = -1 if fG[x] else 1
        fh_x = fH[x]
        base = x * qN
        for y_idx in range(qN):
            xBy = fq.zero
            By = By_list[y_idx]
            for i in range(N):
                if bits[i]:
                    xBy = fq.add(xBy, By[i])
            total_fq = fq.add(fh_x, fq.add(xBy, fC[y_idx]))
            signs[base + y_idx] = sgn
            exps[base + y_idx] = fq.trace_fp(total_fq)

    # Check all balanced cuts (|A| = N // 2)
    k = N // 2
    for A in itertools.combinations(range(N), k):
        A_set = set(A)
        T = [i for i in range(N) if i not in A_set]
        # Map each (x_A, y_A) to vector over (x_T, y_T)
        # Enumerate A indices and T indices
        t_x_vals = list(itertools.product(range(2), repeat=len(T)))
        a_x_vals = list(itertools.product(range(2), repeat=k))
        t_y_vals = list(itertools.product(range(q), repeat=len(T)))
        a_y_vals = list(itertools.product(range(q), repeat=k))

        # Precompute bitmasks & y_int offsets for A and T
        def build_offsets(parties: list[int] | tuple[int, ...], x_vecs: list[tuple[int, ...]], y_vecs: list[tuple[int, ...]]) -> list[tuple[int, int]]:
            x_shifts = [1 << i for i in parties]
            y_weights = [q ** (N - 1 - i) for i in parties]
            x_offs = [sum(b * w for b, w in zip(xv, x_shifts)) for xv in x_vecs]
            y_offs = [sum(y * w for y, w in zip(yv, y_weights)) for yv in y_vecs]
            return [(xo, yo) for xo in x_offs for yo in y_offs]

        A_states = build_offsets(A, a_x_vals, a_y_vals)
        T_states = build_offsets(T, t_x_vals, t_y_vals)
        expected_diag = len(T_states)
        dim_A = len(A_states)
        dim_T = len(T_states)

        # Build exact int64 indicator-sign matrices B[r] of shape (dim_A, dim_T) for each zeta_p^r
        a_xo = np.array([x for x, _ in A_states], dtype=np.int64)[:, None]
        a_yo = np.array([y for _, y in A_states], dtype=np.int64)[:, None]
        t_xo = np.array([x for x, _ in T_states], dtype=np.int64)[None, :]
        t_yo = np.array([y for _, y in T_states], dtype=np.int64)[None, :]
        flat_idx = (a_xo + t_xo) * qN + (a_yo + t_yo)

        signs_arr = np.array(signs, dtype=np.int64)[flat_idx]
        exps_arr = np.array(exps, dtype=np.int64)[flat_idx]

        B_mats = [np.where(exps_arr == r, signs_arr, 0).astype(np.int64) for r in range(p)]
        # Accumulate C[s] = sum_r B[r] @ B[(r - s) % p].T in exact int64 arithmetic
        C_mats = [np.zeros((dim_A, dim_A), dtype=np.int64) for _ in range(p)]
        for r in range(p):
            Br = B_mats[r]
            for s in range(p):
                C_mats[s] += Br @ B_mats[(r - s) % p].T
        C_mats[0] -= expected_diag * np.eye(dim_A, dtype=np.int64)

        # In Z[zeta_p] (p prime), sum_s C[s] * zeta_p^s == 0 iff C[s] == C[0] for all s!
        for s in range(1, p):
            if not np.array_equal(C_mats[s], C_mats[0]):
                return False, f"Dense partial trace failed on cut A={A} at power s={s}"

    return True, f"Dense exact Z[zeta_{p}] partial trace verified across all {sp.binomial(N, k)} cuts"


def verify_certificate(path: Path, run_dense: bool = False) -> tuple[bool, dict[str, Any]]:
    t0 = time.perf_counter()
    data = json.loads(path.read_text())

    ctype = data.get("type") or data.get("cert_type")
    if ctype != "mixed_phase_kitamura":
        return False, {"error": f"Expected type mixed_phase_kitamura, got {ctype}"}

    N = int(data["n"])
    d = int(data["d"])
    q = int(data["q"])
    if "p" in data and "e" in data:
        p = int(data["p"])
        e = int(data["e"])
    elif sp.isprime(q):
        p = q
        e = 1
    else:
        return False, {"error": f"Composite q={q} requires explicit prime p and degree e"}
    if p ** e != q or d != 2 * q:
        return False, {"error": f"Invalid parameters: d={d}, q={q}, p={p}, e={e}"}

    poly_coeffs = data.get("irreducible_poly")
    fq = FqField(p, e, poly_coeffs)

    G_raw = data["G"]
    H_raw = data["H"]
    B_raw = data["B"]
    C_raw = data["C"]

    for name, mat in (("G", G_raw), ("H", H_raw), ("B", B_raw), ("C", C_raw)):
        if len(mat) != N or any(len(row) != N for row in mat):
            return False, {"error": f"Matrix {name} must be {N}x{N}"}

    G = [[int(val) & 1 for val in row] for row in G_raw]
    for name, mat in (("G", G),):
        for i in range(N):
            if mat[i][i] != 0:
                return False, {"error": f"{name} must have zero diagonal"}
            for j in range(i + 1, N):
                if mat[i][j] != mat[j][i]:
                    return False, {"error": f"{name} must be symmetric"}

    H = [[fq.norm_elem(v) for v in row] for row in H_raw]
    B = [[fq.norm_elem(v) for v in row] for row in B_raw]
    C = [[fq.norm_elem(v) for v in row] for row in C_raw]

    for name, mat in (("H", H), ("C", C)):
        for i in range(N):
            if mat[i][i] != fq.zero:
                return False, {"error": f"{name} must have zero diagonal"}
            for j in range(i + 1, N):
                if mat[i][j] != mat[j][i]:
                    return False, {"error": f"{name} must be symmetric"}

    g3_triples: list[tuple[int, int, int]] = []
    if "G3" in data and data["G3"]:
        seen = set()
        for tri in data["G3"]:
            if len(tri) != 3:
                return False, {"error": f"Invalid G3 triple {tri}"}
            a, b, c = sorted(int(x) for x in tri)
            if not (0 <= a < b < c < N):
                return False, {"error": f"G3 triple out of bounds or duplicate indices: {tri}"}
            if (a, b, c) in seen:
                return False, {"error": f"Duplicate G3 triple: {(a, b, c)}"}
            seen.add((a, b, c))
            g3_triples.append((a, b, c))

    k = N // 2
    t_len = N - k
    cuts_checked = 0
    soluble_betas_total = 0

    for A in itertools.combinations(range(N), k):
        A_set = set(A)
        T = [j for j in range(N) if j not in A_set]

        C_TA = [[C[t_idx][a_idx] for a_idx in A] for t_idx in T]
        rank, R = fq.rref_with_transform(C_TA)
        if rank != k:
            return False, {"error": f"C_TA failed full column rank on cut A={A}: rank={rank} < {k}"}

        # Verify R * C_TA == [I_k; 0]
        for r_i in range(t_len):
            for c_j in range(k):
                acc = fq.zero
                for m in range(t_len):
                    acc = fq.add(acc, fq.mul(R[r_i][m], C_TA[m][c_j]))
                expected = fq.one if (r_i < k and r_i == c_j) else fq.zero
                if acc != expected:
                    return False, {"error": "Internal RREF check failed"}

        C_plus = R[:k]
        P_null = R[k:]

        G_TA = [[G[t_idx][a_idx] for a_idx in A] for t_idx in T]
        H_TA = [[H[t_idx][a_idx] for a_idx in A] for t_idx in T]
        B_TA = [[B[t_idx][a_idx] for a_idx in A] for t_idx in T]
        B_AT_T = [[B[a_idx][t_idx] for a_idx in A] for t_idx in T]  # (B_AT)^T has shape |T| x |A|

        if not g3_triples:
            # Exact Pandya Proposition 2 verification over all nonzero beta in {0, +-1}^k
            for beta_int in itertools.product((0, 1, -1), repeat=k):
                if all(b == 0 for b in beta_int):
                    continue
                beta_fq = [fq.from_int_sign(b) for b in beta_int]
                # rhs = -B_AT^T * beta
                rhs = []
                for ti in range(t_len):
                    acc = fq.zero
                    for ai in range(k):
                        if beta_int[ai] != 0:
                            acc = fq.add(acc, fq.mul(B_AT_T[ti][ai], beta_fq[ai]))
                    rhs.append(fq.neg(acc))

                # Check solubility: P_null * rhs == 0
                soluble = True
                for row in P_null:
                    acc = fq.zero
                    for m in range(t_len):
                        acc = fq.add(acc, fq.mul(row[m], rhs[m]))
                    if acc != fq.zero:
                        soluble = False
                        break
                if not soluble:
                    continue

                soluble_betas_total += 1
                delta = []
                for ai in range(k):
                    acc = fq.zero
                    for ti in range(t_len):
                        acc = fq.add(acc, fq.mul(C_plus[ai][ti], rhs[ti]))
                    delta.append(acc)

                # Independent cross-check: C_TA * delta == rhs
                for ti in range(t_len):
                    acc = fq.zero
                    for ai in range(k):
                        acc = fq.add(acc, fq.mul(C_TA[ti][ai], delta[ai]))
                    if acc != rhs[ti]:
                        return False, {"error": "Independent C_TA * delta == rhs check failed"}

                # Binary sum vanishing factor check
                abs_beta = [abs(b) for b in beta_int]
                found_witness = False
                for ti in range(t_len):
                    sigma_j = sum(G_TA[ti][ai] * abs_beta[ai] for ai in range(k)) & 1
                    if sigma_j != 1:
                        continue
                    c_j = fq.zero
                    for ai in range(k):
                        c_j = fq.add(c_j, fq.mul(H_TA[ti][ai], beta_fq[ai]))
                        c_j = fq.add(c_j, fq.mul(B_TA[ti][ai], delta[ai]))
                    if fq.trace_fp(c_j) == 0:
                        found_witness = True
                        break
                if not found_witness:
                    return False, {
                        "error": f"Cancellation failed on cut A={A} for soluble beta={beta_int}"
                    }
        else:
            # General cubic G3 path: must evaluate exact cyclotomic sum over F_2^T for every
            # (x_A, x'_A) pair whose beta = x_A - x'_A is soluble (including beta == 0 -> delta == 0? No, beta=0 has x_A=x'_A, delta != 0 insoluble since C_TA full rank!)
            # Collect G3 triples intersecting T:
            # - 1 vertex in T, 2 in A: (t_local, a1_local, a2_local)
            # - 2 vertices in T, 1 in A: (t1_local, t2_local, a_local)
            t_pos = {party: idx for idx, party in enumerate(T)}
            a_pos = {party: idx for idx, party in enumerate(A)}
            tri_1T_2A: list[tuple[int, int, int]] = []
            tri_2T_1A: list[tuple[int, int, int]] = []
            for p1, p2, p3 in g3_triples:
                in_t = [x for x in (p1, p2, p3) if x in t_pos]
                in_a = [x for x in (p1, p2, p3) if x in a_pos]
                if len(in_t) == 1 and len(in_a) == 2:
                    tri_1T_2A.append((t_pos[in_t[0]], a_pos[in_a[0]], a_pos[in_a[1]]))
                elif len(in_t) == 2 and len(in_a) == 1:
                    tri_2T_1A.append((t_pos[in_t[0]], t_pos[in_t[1]], a_pos[in_a[0]]))

            # Precompute soluble deltas keyed by beta
            soluble_map: dict[tuple[int, ...], list[Any]] = {}
            for beta_int in itertools.product((0, 1, -1), repeat=k):
                if all(b == 0 for b in beta_int):
                    continue
                beta_fq = [fq.from_int_sign(b) for b in beta_int]
                rhs = []
                for ti in range(t_len):
                    acc = fq.zero
                    for ai in range(k):
                        if beta_int[ai] != 0:
                            acc = fq.add(acc, fq.mul(B_AT_T[ti][ai], beta_fq[ai]))
                    rhs.append(fq.neg(acc))
                if any(
                    sum((1 if False else 0) for _ in ()) == 1 for _ in ()
                ):  # dummy no-op
                    pass
                soluble = True
                for row in P_null:
                    acc = fq.zero
                    for m in range(t_len):
                        acc = fq.add(acc, fq.mul(row[m], rhs[m]))
                    if acc != fq.zero:
                        soluble = False
                        break
                if soluble:
                    delta = []
                    for ai in range(k):
                        acc = fq.zero
                        for ti in range(t_len):
                            acc = fq.add(acc, fq.mul(C_plus[ai][ti], rhs[ti]))
                        delta.append(acc)
                    soluble_map[beta_int] = delta

            soluble_betas_total += len(soluble_map)
            xT_bits_list = [tuple((m >> j) & 1 for j in range(t_len)) for m in range(1 << t_len)]
            for xA in itertools.product((0, 1), repeat=k):
                for xAp in itertools.product((0, 1), repeat=k):
                    beta_int = tuple(xA[i] - xAp[i] for i in range(k))
                    if beta_int not in soluble_map:
                        continue
                    delta = soluble_map[beta_int]
                    beta_fq = [fq.from_int_sign(b) for b in beta_int]
                    abs_beta = [abs(b) for b in beta_int]
                    # Linear bit vector on T and linear F_p phase vector on T
                    lin_bit = [
                        sum(G_TA[ti][ai] * abs_beta[ai] for ai in range(k)) & 1
                        for ti in range(t_len)
                    ]
                    for ti, a1, a2 in tri_1T_2A:
                        lin_bit[ti] ^= (xA[a1] & xA[a2]) ^ (xAp[a1] & xAp[a2])
                    quad_pairs = [
                        (t1, t2) for t1, t2, a1 in tri_2T_1A if abs_beta[a1] == 1
                    ]
                    c_fp = []
                    for ti in range(t_len):
                        cj = fq.zero
                        for ai in range(k):
                            cj = fq.add(cj, fq.mul(H_TA[ti][ai], beta_fq[ai]))
                            cj = fq.add(cj, fq.mul(B_TA[ti][ai], delta[ai]))
                        c_fp.append(fq.trace_fp(cj))
                    cyc = [0] * p
                    for xt in xT_bits_list:
                        sbit = 0
                        ph = 0
                        for ti in range(t_len):
                            if xt[ti]:
                                sbit ^= lin_bit[ti]
                                ph = (ph + c_fp[ti]) % p
                        for t1, t2 in quad_pairs:
                            if xt[t1] and xt[t2]:
                                sbit ^= 1
                        cyc[ph] += -1 if sbit else 1
                    if not is_zero_cyclotomic(cyc, p):
                        return False, {
                            "error": f"Cubic G3 exact Z[zeta_{p}] cancellation failed on cut A={A}, xA={xA}, xAp={xAp}"
                        }

        cuts_checked += 1

    dense_msg = "Not requested"
    if run_dense:
        ok_d, dense_msg = dense_crosscheck(N, fq, G, H, B, C, g3_triples)
        if not ok_d:
            return False, {"error": dense_msg}

    elapsed = time.perf_counter() - t0
    return True, {
        "status": "PASS",
        "n": N,
        "d": d,
        "q": q,
        "p": p,
        "e": e,
        "has_cubic_G3": bool(g3_triples),
        "cuts_checked": cuts_checked,
        "soluble_betas_total": soluble_betas_total,
        "dense_crosscheck": dense_msg,
        "elapsed_sec": round(elapsed, 4),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Clean-room Type C (mixed_phase_kitamura) verifier")
    parser.add_argument("cert_path", type=Path)
    parser.add_argument("--dense-crosscheck", action="store_true", help="Verify full dense partial trace for small N")
    args = parser.parse_args()

    ok, info = verify_certificate(args.cert_path, run_dense=args.dense_crosscheck)
    print(json.dumps(info, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
