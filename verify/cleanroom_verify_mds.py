#!/usr/bin/env python3
"""
Independent Clean-Room Verifier for Type A Certificates (hsd_mds_fq2).

Zero shared code with compute/mds/. Uses sympy for polynomial irreducibility
and algebraic verification, plus exact finite-field arithmetic over F_p[t]/(P(t))
to verify:
  1. P(t) is monic and irreducible of degree 2e over GF(p).
  2. Frobenius involution x -> x^q satisfies x^{q^2} = x and defines conjugation.
  3. A * conj(A)^T = -I_k identically in F_{q^2}.
  4. ALL (2k choose k) - 1 nonempty square submatrices A[R, C] have det != 0.
  5. If n = 2k - 1 (odd projection), explicitly constructs the F_q-symplectic
     stabilizer matrix H_proj on 2k - 1 qudits, verifies isotropy and full rank,
     and verifies no nonzero stabilizer element has support <= k - 1 across all
     (2k-1 choose k-1) balanced bipartitions.
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
import time
from pathlib import Path
from typing import Any

import sympy as sp
from sympy.polys.domains import GF
from sympy.polys.polytools import Poly


class CleanRoomFq2:
    """Self-contained F_{q^2} = F_p[t] / (P(t)) arithmetic."""

    def __init__(self, p: int, poly_coeffs: list[int]) -> None:
        self.p = int(p)
        self.deg = len(poly_coeffs) - 1
        if self.deg < 2 or self.deg % 2 != 0:
            raise ValueError(f"P(t) must have even degree >= 2, got {self.deg}")
        self.e = self.deg // 2
        self.q = self.p ** self.e

        t = sp.Symbol("t")
        expr = sum((int(c) % self.p) * (t ** i) for i, c in enumerate(poly_coeffs))
        sym_poly = Poly(expr, t, domain=GF(self.p))
        if sym_poly.degree() != self.deg:
            raise ValueError("Polynomial leading coefficient vanishes mod p")
        if int(sym_poly.LC()) != 1:
            raise ValueError("P(t) must be monic over F_p")
        if not sym_poly.is_irreducible:
            raise ValueError(f"P(t) is NOT irreducible over GF({self.p})")

        self.mod_coeffs = [int(c) % self.p for c in poly_coeffs]
        self.zero = tuple([0] * self.deg)
        self.one = tuple([1] + [0] * (self.deg - 1))

        # Precompute Frobenius matrix: t^q mod P(t) and powers (t^r)^q mod P(t)
        self._frob_basis = []
        t_elem = tuple([0, 1] + [0] * (self.deg - 2))
        t_q = self.pow(t_elem, self.q)
        cur = self.one
        for _ in range(self.deg):
            self._frob_basis.append(cur)
            cur = self.mul(cur, t_q)

        # Verify Frobenius is an involution on basis elements
        for r in range(self.deg):
            basis_r = tuple(1 if i == r else 0 for i in range(self.deg))
            if self.conj(self.conj(basis_r)) != basis_r:
                raise ValueError("Frobenius x -> x^q failed involution check")

    def normalize(self, v: list[int] | tuple[int, ...]) -> tuple[int, ...]:
        if len(v) != self.deg:
            raise ValueError(f"Expected length {self.deg} vector, got {len(v)}")
        return tuple(int(x) % self.p for x in v)

    def add(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        p = self.p
        return tuple((x + y) % p for x, y in zip(a, b))

    def sub(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        p = self.p
        return tuple((x - y) % p for x, y in zip(a, b))

    def neg(self, a: tuple[int, ...]) -> tuple[int, ...]:
        p = self.p
        return tuple((-x) % p for x in a)

    def mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        p = self.p
        d = self.deg
        prod = [0] * (2 * d - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    prod[i + j] += ai * bj
        mod_c = self.mod_coeffs
        for k in range(2 * d - 2, d - 1, -1):
            ck = prod[k] % p
            if ck:
                for i in range(d):
                    prod[k - d + i] -= ck * mod_c[i]
            prod[k] = 0
        return tuple(prod[i] % p for i in range(d))

    def pow(self, a: tuple[int, ...], exp: int) -> tuple[int, ...]:
        res = self.one
        base = a
        e = exp
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a: tuple[int, ...]) -> tuple[int, ...]:
        if a == self.zero:
            raise ZeroDivisionError("Zero has no inverse in F_{q^2}")
        # Fermat's little theorem in F_{q^2}: a^{q^2 - 2} = a^{-1}
        return self.pow(a, self.q * self.q - 2)

    def conj(self, a: tuple[int, ...]) -> tuple[int, ...]:
        p = self.p
        d = self.deg
        out = [0] * d
        for r, ar in enumerate(a):
            if ar:
                fb = self._frob_basis[r]
                for i in range(d):
                    out[i] += ar * fb[i]
        return tuple(x % p for x in out)

    def trace_q2_to_q(self, a: tuple[int, ...]) -> tuple[int, ...]:
        return self.add(a, self.conj(a))

    def det_is_nonzero(self, mat: list[list[tuple[int, ...]]]) -> bool:
        """Exact Gaussian elimination over F_{q^2} returning True iff det(mat) != 0."""
        m = len(mat)
        work = [row[:] for row in mat]
        for col in range(m):
            piv = -1
            for row in range(col, m):
                if work[row][col] != self.zero:
                    piv = row
                    break
            if piv == -1:
                return False
            if piv != col:
                work[col], work[piv] = work[piv], work[col]
            inv_piv = self.inv(work[col][col])
            for row in range(col + 1, m):
                factor = work[row][col]
                if factor == self.zero:
                    continue
                mult = self.mul(factor, inv_piv)
                for c in range(col, m):
                    work[row][c] = self.sub(work[row][c], self.mul(mult, work[col][c]))
        return True

    def rank_over_fq(self, rows: list[list[tuple[int, ...]]], ncols: int) -> int:
        """Compute rank over F_q of a matrix whose entries lie in F_q subset F_{q^2}."""
        # Note: entries lie in F_q, so F_{q^2} Gaussian elimination gives identical rank over F_q!
        work = [r[:] for r in rows]
        rank = 0
        for col in range(ncols):
            piv = -1
            for r in range(rank, len(work)):
                if work[r][col] != self.zero:
                    piv = r
                    break
            if piv == -1:
                continue
            work[rank], work[piv] = work[piv], work[rank]
            inv_piv = self.inv(work[rank][col])
            for r in range(rank + 1, len(work)):
                factor = work[r][col]
                if factor == self.zero:
                    continue
                mult = self.mul(factor, inv_piv)
                for c in range(col, ncols):
                    work[r][c] = self.sub(work[r][c], self.mul(mult, work[rank][c]))
            rank += 1
        return rank


def verify_odd_projection(fq2: CleanRoomFq2, A: list[list[tuple[int, ...]]], k: int) -> tuple[bool, str]:
    """
    Construct the explicit F_q-symplectic stabilizer matrix H_proj on n = 2k - 1 qudits
    by projecting the last party onto |0> (selecting x_{2k-1} = 0 in C) and dropping it.
    Verifies isotropy, full rank 2k - 1, and rank == 2k - 1 on every (k-1)-party complement.
    """
    # Build G = [I_k | A] of shape k x 2k over F_{q^2}
    G = []
    for i in range(k):
        row = [fq2.zero] * k + A[i][:]
        row[i] = fq2.one
        G.append(row)

    # Find beta in F_{q^2}^* with beta^q = -beta (so Tr_{q^2/q}(beta) = 0)
    beta = None
    # Search small elements first
    for coeffs in itertools.product(range(fq2.p), repeat=fq2.deg):
        cand = tuple(coeffs)
        if cand == fq2.zero:
            continue
        if fq2.add(cand, fq2.conj(cand)) == fq2.zero:
            beta = cand
            break
    if beta is None:
        return False, "Failed to find skew-Hermitian element beta in F_{q^2}^*"

    # Find gamma in F_{q^2} \ F_q and normalize so Tr_{q^2/q}(beta * gamma) == 1
    gamma = None
    for coeffs in itertools.product(range(fq2.p), repeat=fq2.deg):
        cand = tuple(coeffs)
        if fq2.conj(cand) == cand:
            continue
        tr = fq2.trace_q2_to_q(fq2.mul(beta, cand))
        if tr != fq2.zero:
            gamma = fq2.mul(cand, fq2.inv(tr))
            break
    if gamma is None:
        return False, "Failed to find dual basis element gamma in F_{q^2}"

    # Verify basis decomposition: any u in F_{q^2} satisfies u = x*1 + z*gamma with x, z in F_q:
    # z = Tr_{q^2/q}(beta * u), x = u - z * gamma, and conj(x) == x, conj(z) == z.
    def decompose(u: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        z = fq2.trace_q2_to_q(fq2.mul(beta, u))
        x = fq2.sub(u, fq2.mul(z, gamma))
        assert fq2.conj(x) == x and fq2.conj(z) == z
        return x, z

    # Generate the 2k rows over F_q (G_i and gamma * G_i) in symplectic coordinates (x_0..x_{2k-1}, z_0..z_{2k-1})
    H_full: list[list[tuple[int, ...]]] = []
    for i in range(k):
        for mult in (fq2.one, gamma):
            row_x = []
            row_z = []
            for j in range(2 * k):
                xj, zj = decompose(fq2.mul(mult, G[i][j]))
                row_x.append(xj)
                row_z.append(zj)
            H_full.append(row_x + row_z)

    # Check symplectic isotropy of H_full over F_q
    for r1 in range(2 * k):
        for r2 in range(r1, 2 * k):
            ip = fq2.zero
            for j in range(2 * k):
                term = fq2.sub(
                    fq2.mul(H_full[r1][j], H_full[r2][2 * k + j]),
                    fq2.mul(H_full[r1][2 * k + j], H_full[r2][j]),
                )
                ip = fq2.add(ip, term)
            if ip != fq2.zero:
                return False, f"Full F_q stabilizer failed symplectic isotropy at ({r1},{r2})"

    # Enforce x_{2k-1} == 0 (column index 2k - 1) via Gaussian elimination on that column
    last_x_col = 2 * k - 1
    piv_row = None
    for r in range(2 * k):
        if H_full[r][last_x_col] != fq2.zero:
            piv_row = r
            break
    if piv_row is None:
        return False, "Last x-coordinate vanishes identically on full stabilizer"

    inv_p = fq2.inv(H_full[piv_row][last_x_col])
    H_proj: list[list[tuple[int, ...]]] = []
    n_proj = 2 * k - 1
    for r in range(2 * k):
        if r == piv_row:
            continue
        factor = fq2.mul(H_full[r][last_x_col], inv_p)
        new_row = [
            fq2.sub(H_full[r][c], fq2.mul(factor, H_full[piv_row][c]))
            for c in range(4 * k)
        ]
        assert new_row[last_x_col] == fq2.zero
        # Drop party 2k-1 (columns last_x_col and 4*k - 1)
        proj_row = new_row[:n_proj] + new_row[2 * k : 2 * k + n_proj]
        H_proj.append(proj_row)

    # Verify projected isotropy and rank 2k - 1
    for r1 in range(n_proj):
        for r2 in range(r1, n_proj):
            ip = fq2.zero
            for j in range(n_proj):
                term = fq2.sub(
                    fq2.mul(H_proj[r1][j], H_proj[r2][n_proj + j]),
                    fq2.mul(H_proj[r1][n_proj + j], H_proj[r2][j]),
                )
                ip = fq2.add(ip, term)
            if ip != fq2.zero:
                return False, f"Projected stabilizer failed isotropy at ({r1},{r2})"

    if fq2.rank_over_fq(H_proj, 2 * n_proj) != n_proj:
        return False, "Projected stabilizer does not have full rank 2k-1"

    # Verify all (2k-1 choose k-1) balanced bipartitions (|S| = k - 1, |S^c| = k):
    # No nonzero stabilizer element may be supported inside S <=> rank(H_proj[:, S^c]) == 2k - 1
    all_parties = set(range(n_proj))
    checked = 0
    for S_tuple in itertools.combinations(range(n_proj), k - 1):
        Sc = sorted(all_parties - set(S_tuple))
        cols = Sc + [n_proj + j for j in Sc]
        sub_rows = [[row[c] for c in cols] for row in H_proj]
        if fq2.rank_over_fq(sub_rows, len(cols)) != n_proj:
            return False, f"Projected state failed purity on cut S={S_tuple}"
        checked += 1

    return True, f"Projected AME({n_proj},{fq2.q}) stabilizer verified across all {checked} balanced cuts"


def verify_certificate(path: Path, skip_minors: bool = False) -> tuple[bool, dict[str, Any]]:
    t0 = time.perf_counter()
    data = json.loads(path.read_text())

    ctype = data.get("type") or data.get("cert_type")
    if ctype != "hsd_mds_fq2":
        return False, {"error": f"Expected type hsd_mds_fq2, got {ctype}"}

    n = int(data["n"])
    d = int(data["d"])
    p = int(data["p"])
    e = int(data["e"])
    k = int(data["k"])

    if not sp.isprime(p):
        return False, {"error": f"p={p} is not prime"}
    if p ** e != d:
        return False, {"error": f"d={d} != p^e = {p}^{e}"}
    if n not in (2 * k, 2 * k - 1):
        return False, {"error": f"Invalid n={n} for k={k} (must be 2k or 2k-1)"}

    poly_coeffs = data.get("irreducible_poly") or data.get("irreducible_poly_coeffs_low_to_high")
    if not poly_coeffs or len(poly_coeffs) != 2 * e + 1:
        return False, {"error": f"irreducible_poly must have length {2*e+1}"}

    fq2 = CleanRoomFq2(p, poly_coeffs)

    A_raw = data.get("A") or data.get("matrix_A_poly_coeffs")
    if not A_raw or len(A_raw) != k or any(len(row) != k for row in A_raw):
        return False, {"error": f"A must be {k}x{k}"}

    A = [[fq2.normalize(cell) for cell in row] for row in A_raw]

    # Check Hermitian self-duality: A * conj(A)^T == -I_k
    minus_one = fq2.neg(fq2.one)
    for i in range(k):
        for j in range(k):
            acc = fq2.zero
            for m in range(k):
                acc = fq2.add(acc, fq2.mul(A[i][m], fq2.conj(A[j][m])))
            target = minus_one if i == j else fq2.zero
            if acc != target:
                return False, {"error": f"Hermitian self-duality failed at ({i},{j}): got {acc}, expected {target}"}

    minors_checked = 0
    if not skip_minors:
        # Exhaustively verify ALL (2k choose k) - 1 square submatrices
        for r in range(1, k + 1):
            for R in itertools.combinations(range(k), r):
                for C in itertools.combinations(range(k), r):
                    sub = [[A[ri][ci] for ci in C] for ri in R]
                    if not fq2.det_is_nonzero(sub):
                        return False, {"error": f"Singular {r}x{r} minor at R={R}, C={C}"}
                    minors_checked += 1

    proj_msg = "N/A (even n)"
    if n == 2 * k - 1:
        ok_proj, proj_msg = verify_odd_projection(fq2, A, k)
        if not ok_proj:
            return False, {"error": proj_msg}

    elapsed = time.perf_counter() - t0
    return True, {
        "status": "PASS",
        "n": n,
        "d": d,
        "p": p,
        "e": e,
        "k": k,
        "minors_checked": minors_checked,
        "projection_check": proj_msg,
        "elapsed_sec": round(elapsed, 4),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Clean-room Type A (hsd_mds_fq2) verifier")
    parser.add_argument("cert_path", type=Path)
    parser.add_argument("--skip-minors", action="store_true", help="Only check P(t), A*A^H=-I, and projection")
    args = parser.parse_args()

    ok, info = verify_certificate(args.cert_path, skip_minors=args.skip_minors)
    print(json.dumps(info, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
