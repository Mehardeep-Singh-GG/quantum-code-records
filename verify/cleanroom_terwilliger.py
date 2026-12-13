#!/usr/bin/env python3
"""
Independent Clean-Room Qudit Terwilliger & Level-2 Constraint Builder (d = 2, 3, 4).

Zero shared code with compute/sdp/.
Reconstructs from first principles (in exact Fractions / Q(sqrt(3)) arithmetic):
  1. Unique pure-state Shor-Laflamme weights A_w (w=0..n) via Krawtchouk MacWilliams.
  2. Exact general-D Rains / Huber-Eltschka-Siewert shadow coefficients S_k (k=0..n).
  3. Orbit enumerations & multiplicities gamma_D(c) for d=2, 4 (Sp(4,2)), 3 (SL(2,3)).
  4. Exact linear equality system E x = b_eq (fixed A_w, Proj, PT3).
  5. Exact congruence-scaled Terwilliger Primal & Complement blocks (pure Q for d=2,4;
     realified Q(sqrt(3)) for d=3) and congruence-scaled W^(3) Brauer blocks (pure Q).
"""

from __future__ import annotations

import itertools
import math
from collections import defaultdict
from fractions import Fraction
from typing import Any

import sympy as sp


def comb0(n: int, k: int) -> int:
    return 0 if k < 0 or k > n else math.comb(n, k)


def fact(k: int) -> int:
    return math.factorial(k)


def krawtchouk(n: int, q: int, j: int, w: int) -> int:
    """K_j(w; n, q) = sum_r (-1)^r (q-1)^{j-r} binom(w, r) binom(n-w, j-r)."""
    s = 0
    for r in range(max(0, j - (n - w)), min(j, w) + 1):
        s += ((-1) ** r) * ((q - 1) ** (j - r)) * math.comb(w, r) * math.comb(n - w, j - r)
    return s


def compute_pure_ame_A(n: int, D: int) -> list[Fraction]:
    """Solve uniquely for pure AME(n, D) Shor-Laflamme weights A_0..A_n in exact Q."""
    delta = n // 2 + 1
    q = D * D
    unknowns = list(range(delta, n + 1))
    m = len(unknowns)
    # Use MacWilliams equations j = 0 .. m-1 (or all j = 0..n; take j = 0..n and solve via sympy RREF)
    rows = []
    for j in range(n + 1):
        row = [
            sp.Rational(krawtchouk(n, q, j, w) - (D ** n if w == j else 0), D ** n)
            for w in unknowns
        ]
        rhs = -sp.Rational(krawtchouk(n, q, j, 0) - (D ** n if j == 0 else 0), D ** n)
        rows.append(row + [rhs])
    M = sp.Matrix(rows)
    rref, pivots = M.rref()
    if len(pivots) != m:
        raise RuntimeError(f"A_w system not uniquely determined for ({n},{D}): rank={len(pivots)}/{m}")
    A = [Fraction(1)] + [Fraction(0)] * (delta - 1)
    for idx in range(m):
        val = rref[idx, m]
        A.append(Fraction(int(val.p), int(val.q)))
    # Cross-check all B_j == A_j
    for j in range(n + 1):
        Bj = sum(Fraction(krawtchouk(n, q, j, w), D ** n) * A[w] for w in range(n + 1))
        if Bj != A[j]:
            raise RuntimeError(f"MacWilliams mismatch at j={j}")
    return A


def compute_rains_shadows(n: int, D: int, A: list[Fraction]) -> list[Fraction]:
    """Exact general-D Rains / Huber-Eltschka-Siewert shadow S_0..S_n in Q."""
    S: list[Fraction] = []
    denom = D ** n
    for k in range(n + 1):
        acc = Fraction(0)
        for w in range(n + 1):
            inner = 0
            for b in range(max(0, k - (n - w)), min(w, k) + 1):
                inner += (
                    ((-1) ** (w - b))
                    * math.comb(n - w, k - b)
                    * math.comb(w, b)
                    * ((D - 1) ** (n - w - (k - b)))
                    * ((D + 1) ** (k - b))
                )
            acc += A[w] * inner
        S.append(acc / denom)
    return S


def beta_coef(i: int, j: int, k: int, m: int, t: int) -> int:
    s = 0
    for u in range(t, m + 1):
        s += (
            (-1 if ((u - t) & 1) else 1)
            * comb0(u, t)
            * comb0(m - 2 * k, m - k - u)
            * comb0(m - k - u, i - u)
            * comb0(m - k - u, j - u)
        )
    return s


def alpha2_coef(i: int, j: int, t: int, p: int, a: int, k: int) -> int:
    s = 0
    for g in range(max(0, p - (t - a)), min(a, p) + 1):
        s += ((-1) ** (a - g)) * comb0(a, g) * comb0(t - a, p - g) * (2 ** (t - a - p + g))
    return s


# ---------------------------------------------------------------------------
# d = 2 Clean-Room System
# ---------------------------------------------------------------------------

def build_system_d2(n: int, include_proj: bool = True) -> dict[str, Any]:
    delta = n // 2 + 1
    A_w = compute_pure_ame_A(n, 2)
    S_k = compute_rains_shadows(n, 2, A_w)

    def gamma2(i: int, j: int, t: int, p: int) -> int:
        return (3 ** (i + j - t)) * (2 ** (t - p)) * fact(n) // (
            fact(p) * fact(t - p) * fact(i - t) * fact(j - t) * fact(n - i - j + t)
        )

    def is_valid(i: int, j: int, t: int, p: int) -> bool:
        if (t - p) % 2 == 1:
            return False
        k = i + j - t - p
        if 0 < i < delta or 0 < j < delta or 0 < k < delta:
            return False
        return True

    def canon(i: int, j: int, t: int, p: int) -> tuple[int, int, int, int]:
        k = i + j - t - p
        return (tuple(sorted((i, j, k))), t - p)  # type: ignore

    # Collect valid canonical orbit keys
    key_to_tuples: dict[Any, list[tuple[int, int, int, int]]] = defaultdict(list)
    for i in range(n + 1):
        for j in range(n + 1):
            for t in range(min(i, j) + 1):
                if i + j - t > n:
                    continue
                for p in range(t + 1):
                    if is_valid(i, j, t, p):
                        key_to_tuples[canon(i, j, t, p)].append((i, j, t, p))

    # Diagonal fixed keys: ((0, w, w), 0) -> A_w / gamma2(w, 0, 0, 0)
    fixed_vals: dict[Any, Fraction] = {}
    for w in range(n + 1):
        if w == 0 or w >= delta:
            ck = canon(w, 0, 0, 0)
            fixed_vals[ck] = A_w[w] / gamma2(w, 0, 0, 0)

    free_keys = sorted(k for k in key_to_tuples if k not in fixed_vals)
    key_idx = {k: idx for idx, k in enumerate(free_keys)}
    nv = len(free_keys)

    # Linear equalities E x = b_eq from Proj (s in [delta..n], w in {0, delta..s})
    eq_rows: list[tuple[dict[int, Fraction], Fraction]] = []
    if include_proj:
        for s in range(delta, n + 1):
            for w in ([0] + list(range(delta, s + 1))):
                rhs = Fraction(comb0(n - w, s - w) * (2 ** (2 * s - n))) * A_w[w]
                row: dict[int, Fraction] = defaultdict(Fraction)
                for ck, tuples in key_to_tuples.items():
                    c_sum = Fraction(0)
                    for i, j, t, p in tuples:
                        if i == w and n - i - j + t >= n - s:
                            c_sum += comb0(n - i - j + t, n - s) * gamma2(i, j, t, p)
                    if c_sum:
                        if ck in fixed_vals:
                            rhs -= c_sum * fixed_vals[ck]
                        else:
                            row[key_idx[ck]] += c_sum
                if row or rhs != 0:
                    eq_rows.append((dict(row), rhs))

    # Build Terwilliger primal and complement blocks as affine combinations C + sum_v x_v A_v
    blocks = []
    x0_by_w = {w: (A_w[w] / gamma2(w, 0, 0, 0) if (w == 0 or w >= delta) else Fraction(0)) for w in range(n + 1)}

    for a in range(n + 1):
        for k in range(a, (n + a) // 2 + 1):
            idx_all = list(range(k, n + a - k + 1))
            act_p = [i for i in idx_all if i == 0 or i >= delta]
            act_c = [i for i in idx_all if not (a == 0 and k == 0 and i == 0)]

            def build_blk(indices: list[int], is_comp: bool, label: str) -> None:
                m = len(indices)
                if m == 0:
                    return
                const_mat = [[Fraction(0)] * m for _ in range(m)]
                var_mats: dict[int, dict[tuple[int, int], Fraction]] = defaultdict(lambda: defaultdict(Fraction))
                for ri, i in enumerate(indices):
                    for rj in range(ri, m):
                        j = indices[rj]
                        c_val = Fraction(0)
                        v_terms: dict[int, Fraction] = defaultdict(Fraction)
                        for t in range(a, min(i, j) + 1):
                            bcoef = beta_coef(i - a, j - a, k - a, n - a, t - a)
                            if bcoef == 0:
                                continue
                            for p in range(t + 1):
                                if i + j - t > n:
                                    continue
                                acoef = alpha2_coef(i, j, t, p, a, k)
                                if acoef == 0:
                                    continue
                                coef = Fraction(3 ** (i + j - t)) * bcoef * acoef
                                w_k = i + j - t - p
                                if is_comp:
                                    c_val += coef * x0_by_w[w_k]
                                    if is_valid(i, j, t, p):
                                        ck = canon(i, j, t, p)
                                        if ck in fixed_vals:
                                            c_val -= coef * fixed_vals[ck]
                                        else:
                                            v_terms[key_idx[ck]] -= coef
                                else:
                                    if is_valid(i, j, t, p):
                                        ck = canon(i, j, t, p)
                                        if ck in fixed_vals:
                                            c_val += coef * fixed_vals[ck]
                                        else:
                                            v_terms[key_idx[ck]] += coef
                        const_mat[ri][rj] = c_val
                        const_mat[rj][ri] = c_val
                        for vi, val in v_terms.items():
                            if val:
                                var_mats[vi][(ri, rj)] = val
                                if ri != rj:
                                    var_mats[vi][(rj, ri)] = val
                blocks.append({
                    "label": label,
                    "dim": m,
                    "const": const_mat,
                    "vars": {vi: dict(entries) for vi, entries in var_mats.items()},
                })

            build_blk(act_p, False, f"primal_{a}_{k}")
            build_blk(act_c, True, f"comp_{a}_{k}")

    return {
        "n": n, "d": 2, "A_w": A_w, "S_k": S_k,
        "free_keys": free_keys, "fixed_vals": fixed_vals,
        "eq_rows": eq_rows, "blocks": blocks,
    }


# ---------------------------------------------------------------------------
# d = 4 Clean-Room System (Sp(4,2)^n x S_n, pure Q)
# ---------------------------------------------------------------------------

def _poly_mul3(A: dict[tuple[int, int, int], int], B: dict[tuple[int, int, int], int]) -> dict[tuple[int, int, int], int]:
    res: dict[tuple[int, int, int], int] = defaultdict(int)
    for (a1, b1, c1), v1 in A.items():
        for (a2, b2, c2), v2 in B.items():
            res[(a1 + a2, b1 + b2, c1 + c2)] += v1 * v2
    return res


def _poly_pow3(base: dict[tuple[int, int, int], int], e: int) -> dict[tuple[int, int, int], int]:
    res = {(0, 0, 0): 1}
    b = base
    while e > 0:
        if e & 1:
            res = _poly_mul3(res, b)
        b = _poly_mul3(b, b)
        e >>= 1
    return res


def lambda4_table(n9: int, n5: int, t0: int) -> dict[tuple[int, int, int], int]:
    p1 = _poly_pow3({(1, 0, 0): 1, (0, 1, 0): 1, (0, 0, 1): -2}, n9)
    p2 = _poly_pow3({(1, 0, 0): 1, (0, 1, 0): -3, (0, 0, 1): 2}, n5)
    p3 = _poly_pow3({(1, 0, 0): 1, (0, 1, 0): 6, (0, 0, 1): 8}, t0)
    return _poly_mul3(_poly_mul3(p1, p2), p3)


def build_system_d4(n: int, include_proj: bool = True, include_pt3: bool = True) -> dict[str, Any]:
    delta = n // 2 + 1
    A_w = compute_pure_ame_A(n, 4)
    S_k = compute_rains_shadows(n, 4, A_w)

    def gamma4(c: tuple[int, int, int, int, int, int]) -> int:
        c00, c10, c01, ceq, cp, cm = c
        return (
            fact(n) // (fact(c00) * fact(c10) * fact(c01) * fact(ceq) * fact(cp) * fact(cm))
            * (15 ** (c10 + c01 + ceq + cp + cm))
            * (6 ** cp)
            * (8 ** cm)
        )

    def weights4(c: tuple[int, int, int, int, int, int]) -> tuple[int, int, int]:
        c00, c10, c01, ceq, cp, cm = c
        i = c10 + ceq + cp + cm
        j = c01 + ceq + cp + cm
        k = c10 + c01 + cp + cm
        return i, j, k

    def is_valid4(c: tuple[int, int, int, int, int, int]) -> bool:
        if c[5] % 2 == 1:
            return False
        i, j, k = weights4(c)
        return not (0 < i < delta or 0 < j < delta or 0 < k < delta)

    def canon4(c: tuple[int, int, int, int, int, int]) -> tuple[int, tuple[int, int, int], int, int]:
        return (c[0], tuple(sorted((c[1], c[2], c[3]))), c[4], c[5])  # type: ignore

    key_to_tuples: dict[Any, list[tuple[int, int, int, int, int, int]]] = defaultdict(list)
    for c00 in range(n + 1):
      for c10 in range(n - c00 + 1):
        for c01 in range(n - c00 - c10 + 1):
          for ceq in range(n - c00 - c10 - c01 + 1):
            for cp in range(n - c00 - c10 - c01 - ceq + 1):
              cm = n - c00 - c10 - c01 - ceq - cp
              ct = (c00, c10, c01, ceq, cp, cm)
              if is_valid4(ct):
                key_to_tuples[canon4(ct)].append(ct)

    fixed_vals: dict[Any, Fraction] = {}
    for w in range(n + 1):
        if w == 0 or w >= delta:
            ct = (n - w, w, 0, 0, 0, 0)
            fixed_vals[canon4(ct)] = A_w[w] / gamma4(ct)

    free_keys = sorted(k for k in key_to_tuples if k not in fixed_vals)
    key_idx = {k: idx for idx, k in enumerate(free_keys)}

    eq_rows: list[tuple[dict[int, Fraction], Fraction]] = []
    if include_proj:
        for s in range(delta, n + 1):
            for w in ([0] + list(range(delta, s + 1))):
                rhs = Fraction(comb0(n - w, s - w) * (4 ** (2 * s - n))) * A_w[w]
                row: dict[int, Fraction] = defaultdict(Fraction)
                for ck, tuples in key_to_tuples.items():
                    c_sum = Fraction(0)
                    for ct in tuples:
                        if weights4(ct)[0] == w and ct[0] >= n - s:
                            c_sum += comb0(ct[0], n - s) * gamma4(ct)
                    if c_sum:
                        if ck in fixed_vals:
                            rhs -= c_sum * fixed_vals[ck]
                        else:
                            row[key_idx[ck]] += c_sum
                if row or rhs != 0:
                    eq_rows.append((dict(row), rhs))

    if include_pt3:
        for s in range(1, n // 2 + 1):
            rhs = Fraction(16 ** n, 4 ** (2 * s))
            row = defaultdict(Fraction)
            for ck, tuples in key_to_tuples.items():
                c_sum = Fraction(0)
                for ct in tuples:
                    cm = ct[5]
                    inner = sum(
                        ((-1) ** (cm - a)) * comb0(s, a) * comb0(n - s, cm - a)
                        for a in range(max(0, cm - (n - s)), min(s, cm) + 1)
                    )
                    if inner:
                        c_sum += Fraction(gamma4(ct) * inner, comb0(n, cm))
                if c_sum:
                    if ck in fixed_vals:
                        rhs -= c_sum * fixed_vals[ck]
                    else:
                        row[key_idx[ck]] += c_sum
            if row or rhs != 0:
                eq_rows.append((dict(row), rhs))

    x0_by_w = {
        w: (A_w[w] / gamma4((n - w, w, 0, 0, 0, 0)) if (w == 0 or w >= delta) else Fraction(0))
        for w in range(n + 1)
    }
    blocks = []
    for n9 in range(n + 1):
      for n5 in range(n - n9 + 1):
        c_slots = n - n9 - n5
        for k in range(c_slots // 2 + 1):
          idx_all = list(range(k, c_slots - k + 1))
          act_p = [i0 for i0 in idx_all if i0 + n9 + n5 == 0 or i0 + n9 + n5 >= delta]
          act_c = [i0 for i0 in idx_all if not (n9 == 0 and n5 == 0 and k == 0 and i0 == 0)]

          def build_blk4(indices: list[int], is_comp: bool, label: str) -> None:
            m = len(indices)
            if m == 0:
                return
            const_mat = [[Fraction(0)] * m for _ in range(m)]
            var_mats: dict[int, dict[tuple[int, int], Fraction]] = defaultdict(lambda: defaultdict(Fraction))
            for ri, i0 in enumerate(indices):
              for rj in range(ri, m):
                j0 = indices[rj]
                c_val = Fraction(0)
                v_terms: dict[int, Fraction] = defaultdict(Fraction)
                for t0 in range(max(0, i0 + j0 - c_slots), min(i0, j0) + 1):
                  bcoef = beta_coef(i0, j0, k, c_slots, t0)
                  if bcoef == 0:
                      continue
                  lam_tab = lambda4_table(n9, n5, t0)
                  c10 = i0 - t0
                  c01 = j0 - t0
                  c00 = c_slots - i0 - j0 + t0
                  pref = Fraction(15 ** (i0 + j0 - t0)) * bcoef
                  for (ceq, cp, cm), lcoef in lam_tab.items():
                    if ceq + cp + cm != t0 + n9 + n5 or lcoef == 0:
                        continue
                    ct = (c00, c10, c01, ceq, cp, cm)
                    coef = pref * lcoef
                    w_k = c10 + c01 + cp + cm
                    if is_comp:
                        c_val += coef * x0_by_w[w_k]
                        if is_valid4(ct):
                            ck = canon4(ct)
                            if ck in fixed_vals:
                                c_val -= coef * fixed_vals[ck]
                            else:
                                v_terms[key_idx[ck]] -= coef
                    else:
                        if is_valid4(ct):
                            ck = canon4(ct)
                            if ck in fixed_vals:
                                c_val += coef * fixed_vals[ck]
                            else:
                                v_terms[key_idx[ck]] += coef
                const_mat[ri][rj] = c_val
                const_mat[rj][ri] = c_val
                for vi, val in v_terms.items():
                    if val:
                        var_mats[vi][(ri, rj)] = val
                        if ri != rj:
                            var_mats[vi][(rj, ri)] = val
            blocks.append({
                "label": label,
                "dim": m,
                "const": const_mat,
                "vars": {vi: dict(entries) for vi, entries in var_mats.items()},
            })

          build_blk4(act_p, False, f"primal_{n9}_{n5}_{k}")
          build_blk4(act_c, True, f"comp_{n9}_{n5}_{k}")

    return {
        "n": n, "d": 4, "A_w": A_w, "S_k": S_k,
        "free_keys": free_keys, "fixed_vals": fixed_vals,
        "eq_rows": eq_rows, "blocks": blocks,
    }


# ---------------------------------------------------------------------------
# d = 3 Clean-Room System (SL(2,3)^n x S_n, realified Q(sqrt(3)))
# ---------------------------------------------------------------------------

def _q3_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def _q3_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    # Q(sqrt(-3)) where (0, 1)^2 = -3
    return (a[0] * b[0] - 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _poly_mul4_q3(
    A: dict[tuple[int, int, int, int], tuple[Fraction, Fraction]],
    B: dict[tuple[int, int, int, int], tuple[Fraction, Fraction]],
) -> dict[tuple[int, int, int, int], tuple[Fraction, Fraction]]:
    res: dict[tuple[int, int, int, int], tuple[Fraction, Fraction]] = defaultdict(lambda: (Fraction(0), Fraction(0)))
    for k1, v1 in A.items():
        if v1 == (0, 0):
            continue
        for k2, v2 in B.items():
            if v2 == (0, 0):
                continue
            key = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3])
            res[key] = _q3_add(res[key], _q3_mul(v1, v2))
    return res


def _poly_pow4_q3(
    base: dict[tuple[int, int, int, int], tuple[Fraction, Fraction]], e: int
) -> dict[tuple[int, int, int, int], tuple[Fraction, Fraction]]:
    res = {(0, 0, 0, 0): (Fraction(1), Fraction(0))}
    b = base
    while e > 0:
        if e & 1:
            res = _poly_mul4_q3(res, b)
        b = _poly_mul4_q3(b, b)
        e >>= 1
    return res


def lambda3_table(n3: int, np_: int, nm: int, t0: int) -> dict[tuple[int, int, int, int], tuple[Fraction, Fraction]]:
    one = (Fraction(1), Fraction(0))
    mone = (Fraction(-1), Fraction(0))
    is3 = (Fraction(0), Fraction(1))
    mis3 = (Fraction(0), Fraction(-1))
    p1 = _poly_pow4_q3({(1,0,0,0): one, (0,1,0,0): one, (0,0,1,0): mone, (0,0,0,1): mone}, n3)
    p2 = _poly_pow4_q3({(1,0,0,0): one, (0,1,0,0): mone, (0,0,1,0): is3, (0,0,0,1): mis3}, np_)
    p3 = _poly_pow4_q3({(1,0,0,0): one, (0,1,0,0): mone, (0,0,1,0): mis3, (0,0,0,1): is3}, nm)
    p4 = _poly_pow4_q3({(1,0,0,0): one, (0,1,0,0): one, (0,0,1,0): (Fraction(3), Fraction(0)), (0,0,0,1): (Fraction(3), Fraction(0))}, t0)
    return _poly_mul4_q3(_poly_mul4_q3(p1, p2), _poly_mul4_q3(p3, p4))


def build_system_d3(n: int, include_proj: bool = True, include_pt3: bool = True, build_blocks: bool = True) -> dict[str, Any]:
    delta = n // 2 + 1
    A_w = compute_pure_ame_A(n, 3)
    S_k = compute_rains_shadows(n, 3, A_w)

    def gamma3(c: tuple[int, int, int, int, int, int, int]) -> int:
        c00, c10, c01, ceq, copp, cp, cm = c
        return (
            fact(n) // (fact(c00) * fact(c10) * fact(c01) * fact(ceq) * fact(copp) * fact(cp) * fact(cm))
            * (8 ** (c10 + c01 + ceq + copp + cp + cm))
            * (3 ** (cp + cm))
        )

    def weights3(c: tuple[int, int, int, int, int, int, int]) -> tuple[int, int, int]:
        c00, c10, c01, ceq, copp, cp, cm = c
        i = c10 + ceq + copp + cp + cm
        j = c01 + ceq + copp + cp + cm
        k = c10 + c01 + copp + cp + cm
        return i, j, k

    def is_valid3(c: tuple[int, int, int, int, int, int, int]) -> bool:
        i, j, k = weights3(c)
        return not (0 < i < delta or 0 < j < delta or 0 < k < delta)

    def canon3(c: tuple[int, int, int, int, int, int, int]) -> tuple[int, tuple[int, int, int], int, tuple[int, int]]:
        return (c[0], tuple(sorted((c[1], c[2], c[3]))), c[4], tuple(sorted((c[5], c[6]))))  # type: ignore

    key_to_tuples: dict[Any, list[tuple[int, int, int, int, int, int, int]]] = defaultdict(list)
    for c00 in range(n + 1):
      for c10 in range(n - c00 + 1):
        for c01 in range(n - c00 - c10 + 1):
          for ceq in range(n - c00 - c10 - c01 + 1):
            for copp in range(n - c00 - c10 - c01 - ceq + 1):
              for cp in range(n - c00 - c10 - c01 - ceq - copp + 1):
                cm = n - c00 - c10 - c01 - ceq - copp - cp
                ct = (c00, c10, c01, ceq, copp, cp, cm)
                if is_valid3(ct):
                  key_to_tuples[canon3(ct)].append(ct)

    fixed_vals: dict[Any, Fraction] = {}
    for w in range(n + 1):
        if w == 0 or w >= delta:
            ct = (n - w, w, 0, 0, 0, 0, 0)
            fixed_vals[canon3(ct)] = A_w[w] / gamma3(ct)

    free_keys = sorted(k for k in key_to_tuples if k not in fixed_vals)
    key_idx = {k: idx for idx, k in enumerate(free_keys)}

    eq_rows: list[tuple[dict[int, Fraction], Fraction]] = []
    if include_proj:
        for s in range(delta, n + 1):
            for w in ([0] + list(range(delta, s + 1))):
                rhs = Fraction(comb0(n - w, s - w) * (3 ** (2 * s - n))) * A_w[w]
                row: dict[int, Fraction] = defaultdict(Fraction)
                for ck, tuples in key_to_tuples.items():
                    c_sum = Fraction(0)
                    for ct in tuples:
                        if weights3(ct)[0] == w and ct[0] >= n - s:
                            diff = (ct[5] - ct[6]) % 3
                            re_eta = Fraction(1) if diff == 0 else Fraction(1, 2)
                            c_sum += comb0(ct[0], n - s) * gamma3(ct) * re_eta
                    if c_sum:
                        if ck in fixed_vals:
                            rhs -= c_sum * fixed_vals[ck]
                        else:
                            row[key_idx[ck]] += c_sum
                if row or rhs != 0:
                    eq_rows.append((dict(row), rhs))

    if include_pt3:
        # Q_{n,s}(cp, cm) = coeff of y_+^cp y_-^cm y_0^{n-cp-cm} in (y0+y++y-)^s (y0 + w^2 y+ + w y-)^{n-s}
        # In Q(sqrt(-3)): w = (-1 + sqrt(-3))/2, w^2 = (-1 - sqrt(-3))/2.
        # Compute 1D factor polynomial in (y0, yp, ym): (y0 + w^2 yp + w ym)^{n-s} and (y0 + yp + ym)^s
        w1 = (Fraction(-1, 2), Fraction(1, 2))
        w2 = (Fraction(-1, 2), Fraction(-1, 2))
        one_q3 = (Fraction(1), Fraction(0))
        eta_q3 = [
            (Fraction(1), Fraction(0)),
            (Fraction(1, 2), Fraction(1, 2)),
            (Fraction(1, 2), Fraction(-1, 2)),
        ]
        # Precompute Q_{n, s}(cp, cm) for all s in 1..n//2
        for s in range(1, n // 2 + 1):
            # Poly in (cp, cm)
            # (1 + yp + ym)^s -> trinomial s!/(cp1! cm1! ...)
            pA: dict[tuple[int, int], tuple[Fraction, Fraction]] = {}
            for a1 in range(s + 1):
                for b1 in range(s - a1 + 1):
                    pA[(a1, b1)] = (Fraction(fact(s) // (fact(a1) * fact(b1) * fact(s - a1 - b1))), Fraction(0))
            pB: dict[tuple[int, int], tuple[Fraction, Fraction]] = {}
            ns = n - s
            # w2^a2 * w1^b2 = w^{2 a2 + b2}
            w_pows = [(Fraction(1), Fraction(0)), w1, w2]
            for a2 in range(ns + 1):
                for b2 in range(ns - a2 + 1):
                    coef_int = Fraction(fact(ns) // (fact(a2) * fact(b2) * fact(ns - a2 - b2)))
                    wp = w_pows[(2 * a2 + b2) % 3]
                    pB[(a2, b2)] = (coef_int * wp[0], coef_int * wp[1])
            Q_ns: dict[tuple[int, int], tuple[Fraction, Fraction]] = defaultdict(lambda: (Fraction(0), Fraction(0)))
            for (a1, b1), v1 in pA.items():
                for (a2, b2), v2 in pB.items():
                    key = (a1 + a2, b1 + b2)
                    Q_ns[key] = _q3_add(Q_ns[key], _q3_mul(v1, v2))

            rhs = Fraction(9 ** n, 3 ** (2 * s))
            row = defaultdict(Fraction)
            for ck, tuples in key_to_tuples.items():
                c_sum = Fraction(0)
                for ct in tuples:
                    cp, cm = ct[5], ct[6]
                    q_val = Q_ns.get((cp, cm), (Fraction(0), Fraction(0)))
                    if q_val == (0, 0):
                        continue
                    prod_eta = _q3_mul(q_val, eta_q3[(cp - cm) % 3])
                    re_part = prod_eta[0]
                    if re_part:
                        mult_tr = fact(n) // (fact(cp) * fact(cm) * fact(n - cp - cm))
                        c_sum += Fraction(gamma3(ct), mult_tr) * re_part
                if c_sum:
                    if ck in fixed_vals:
                        rhs -= c_sum * fixed_vals[ck]
                    else:
                        row[key_idx[ck]] += c_sum
            if row or rhs != 0:
                eq_rows.append((dict(row), rhs))

    blocks = []
    if build_blocks:
        eta_q3 = [
            (Fraction(1), Fraction(0)),
            (Fraction(1, 2), Fraction(1, 2)),
            (Fraction(1, 2), Fraction(-1, 2)),
        ]
        x0_by_w = {
            w: (A_w[w] / gamma3((n - w, w, 0, 0, 0, 0, 0)) if (w == 0 or w >= delta) else Fraction(0))
            for w in range(n + 1)
        }
        for n3 in range(n + 1):
          for np_ in range(n - n3 + 1):
            for nm in range(np_ + 1):  # conjugate-pair pruning: np_ >= nm
              if n3 + np_ + nm > n:
                  continue
              c_slots = n - n3 - np_ - nm
              for k in range(c_slots // 2 + 1):
                idx_all = list(range(k, c_slots - k + 1))
                act_p = [i0 for i0 in idx_all if i0 + n3 + np_ + nm == 0 or i0 + n3 + np_ + nm >= delta]
                act_c = [i0 for i0 in idx_all if not (n3 == 0 and np_ == 0 and nm == 0 and k == 0 and i0 == 0)]

                def build_blk3(indices: list[int], is_comp: bool, label: str) -> None:
                  m = len(indices)
                  if m == 0:
                      return
                  is_real = (np_ == nm)
                  dim_out = m if is_real else 2 * m
                  # Store each entry as (a_rat, b_rat) representing a + b * sqrt(3) in realified Q(sqrt(3))!
                  # Notice: H = H_Q + i*sqrt(3) K_Q -> [[H_Q, -sqrt(3) K_Q], [sqrt(3) K_Q, H_Q]]
                  # Wait: for H_Q (0 coeff of sqrt(3)) and +/- sqrt(3) K_Q!
                  const_mat = [[(Fraction(0), Fraction(0))] * dim_out for _ in range(dim_out)]
                  var_mats: dict[int, dict[tuple[int, int], tuple[Fraction, Fraction]]] = defaultdict(dict)
                  # Collect affine terms per (ri, rj) in Q(i*sqrt(3)) for Hermitian matrix
                  for ri, i0 in enumerate(indices):
                    for rj in range(ri, m):
                      j0 = indices[rj]
                      c_val = (Fraction(0), Fraction(0))
                      v_terms: dict[int, tuple[Fraction, Fraction]] = defaultdict(lambda: (Fraction(0), Fraction(0)))
                      for t0 in range(max(0, i0 + j0 - c_slots), min(i0, j0) + 1):
                        bcoef = beta_coef(i0, j0, k, c_slots, t0)
                        if bcoef == 0:
                            continue
                        lam_tab = lambda3_table(n3, np_, nm, t0)
                        c10 = i0 - t0
                        c01 = j0 - t0
                        c00 = c_slots - i0 - j0 + t0
                        pref_int = Fraction(8 ** (i0 + j0 - t0)) * bcoef
                        for (ceq, copp, cp, cm), lcoef in lam_tab.items():
                          if ceq + copp + cp + cm != t0 + n3 + np_ + nm or lcoef == (0, 0):
                              continue
                          ct = (c00, c10, c01, ceq, copp, cp, cm)
                          coef_q3 = _q3_mul(lcoef, eta_q3[(cp - cm) % 3])
                          coef_q3 = (pref_int * coef_q3[0], pref_int * coef_q3[1])
                          w_k = c10 + c01 + copp + cp + cm
                          if is_comp:
                              # S_{a,b} = |<E_a^dag E_b>|^2 -> S_tilde has entry x0_by_w[w_k] (WITHOUT eta factor!)
                              s_coef = (pref_int * lcoef[0], pref_int * lcoef[1])
                              c_val = _q3_add(c_val, (s_coef[0] * x0_by_w[w_k], s_coef[1] * x0_by_w[w_k]))
                              if is_valid3(ct):
                                  ck = canon3(ct)
                                  if ck in fixed_vals:
                                      fv = fixed_vals[ck]
                                      c_val = _q3_add(c_val, (-coef_q3[0] * fv, -coef_q3[1] * fv))
                                  else:
                                      v_terms[key_idx[ck]] = _q3_add(v_terms[key_idx[ck]], (-coef_q3[0], -coef_q3[1]))
                          else:
                              if is_valid3(ct):
                                  ck = canon3(ct)
                                  if ck in fixed_vals:
                                      fv = fixed_vals[ck]
                                      c_val = _q3_add(c_val, (coef_q3[0] * fv, coef_q3[1] * fv))
                                  else:
                                      v_terms[key_idx[ck]] = _q3_add(v_terms[key_idx[ck]], coef_q3)

                      if is_real:
                          const_mat[ri][rj] = (c_val[0], Fraction(0))
                          const_mat[rj][ri] = (c_val[0], Fraction(0))
                          for vi, (re_v, _) in v_terms.items():
                              if re_v:
                                  var_mats[vi][(ri, rj)] = (re_v, Fraction(0))
                                  if ri != rj:
                                      var_mats[vi][(rj, ri)] = (re_v, Fraction(0))
                      else:
                          # Embed H = H_Q + i*sqrt(3)*K_Q into [[H_Q, -sqrt(3)*K_Q], [sqrt(3)*K_Q, H_Q]]
                          # Note for rj > ri, H[rj, ri] = H_Q[ri, rj] - i*sqrt(3)*K_Q[ri, rj]
                          const_mat[ri][rj] = (c_val[0], Fraction(0))
                          const_mat[rj][ri] = (c_val[0], Fraction(0))
                          const_mat[m + ri][m + rj] = (c_val[0], Fraction(0))
                          const_mat[m + rj][m + ri] = (c_val[0], Fraction(0))
                          const_mat[ri][m + rj] = (Fraction(0), -c_val[1])
                          const_mat[m + rj][ri] = (Fraction(0), -c_val[1])
                          if ri != rj:
                              const_mat[rj][m + ri] = (Fraction(0), c_val[1])
                              const_mat[m + ri][rj] = (Fraction(0), c_val[1])
                          for vi, (re_v, im_v) in v_terms.items():
                              if re_v:
                                  var_mats[vi][(ri, rj)] = (re_v, Fraction(0))
                                  var_mats[vi][(m + ri, m + rj)] = (re_v, Fraction(0))
                                  if ri != rj:
                                      var_mats[vi][(rj, ri)] = (re_v, Fraction(0))
                                      var_mats[vi][(m + rj, m + ri)] = (re_v, Fraction(0))
                              if im_v:
                                  var_mats[vi][(ri, m + rj)] = (Fraction(0), -im_v)
                                  var_mats[vi][(m + rj, ri)] = (Fraction(0), -im_v)
                                  if ri != rj:
                                      var_mats[vi][(rj, m + ri)] = (Fraction(0), im_v)
                                      var_mats[vi][(m + ri, rj)] = (Fraction(0), im_v)
                  blocks.append({
                      "label": label,
                      "dim": dim_out,
                      "const": const_mat,
                      "vars": {vi: dict(entries) for vi, entries in var_mats.items()},
                  })

                build_blk3(act_p, False, f"primal_{n3}_{np_}_{nm}_{k}")
                build_blk3(act_c, True, f"comp_{n3}_{np_}_{nm}_{k}")

    return {
        "n": n, "d": 3, "A_w": A_w, "S_k": S_k,
        "free_keys": free_keys, "fixed_vals": fixed_vals,
        "eq_rows": eq_rows, "blocks": blocks,
    }


def _poly_mul_dict(A: dict[tuple[int, ...], Any], B: dict[tuple[int, ...], Any], add_fn: Any, mul_fn: Any, zero: Any) -> dict[tuple[int, ...], Any]:
    res: dict[tuple[int, ...], Any] = {}
    for k1, v1 in A.items():
        if v1 == zero:
            continue
        for k2, v2 in B.items():
            if v2 == zero:
                continue
            key = tuple(a + b for a, b in zip(k1, k2))
            prod = mul_fn(v1, v2)
            if key in res:
                res[key] = add_fn(res[key], prod)
            else:
                res[key] = prod
    return {k: v for k, v in res.items() if v != zero}


def _poly_pow_dict(base: dict[tuple[int, ...], Any], e: int, nvars: int, add_fn: Any, mul_fn: Any, zero: Any, one: Any) -> dict[tuple[int, ...], Any]:
    res = {tuple([0] * nvars): one}
    b = base
    while e > 0:
        if e & 1:
            res = _poly_mul_dict(res, b, add_fn, mul_fn, zero)
        b = _poly_mul_dict(b, b, add_fn, mul_fn, zero)
        e >>= 1
    return res


def build_w3_block_d4(
    n: int,
    m1: int,
    ms: int,
    mE: int,
    k: int,
    sys_data: dict[str, Any],
) -> dict[str, Any]:
    """
    Build the exact congruence-scaled W^(3) block (m1, ms, mE, k) over pure Q for d=4.
    Uses D_s^(W) = sqrt(binom(d, s)), replacing sqrt(C(d,s)/C(d,r)) by the exact
    integer multinomial d! / (p!(s-p)!(r-p)!(d-r-s+p)!).
    """
    if m1 + ms + mE != n or k < 0 or 2 * k > mE:
        raise ValueError(f"Invalid W^(3) parameters ({m1},{ms},{mE},{k}) for n={n}")
    d_sym = mE - 2 * k
    delta = n // 2 + 1
    free_idx = {key: idx for idx, key in enumerate(sys_data["free_keys"])}
    fixed_vals = sys_data["fixed_vals"]

    # Represent coefficients in Q(w) with w^2 + w + 1 = 0 and sqrt(3)*i = 1 + 2w ->
    # Wait: work in Q(w, i*sqrt(3))? No! i*sqrt(3) = 2*w + 1 IS ALREADY IN Q(w)!!
    # Check: w = (-1 + i*sqrt(3))/2 => 2w + 1 = i*sqrt(3)!
    # Elements (a, b) in Q(w) represent a + b*w:
    # (a1 + b1 w)(a2 + b2 w) = (a1 a2 - b1 b2) + (a1 b2 + b1 a2 - b1 b2) w!
    def qw_add(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] + y[0], x[1] + y[1])

    def qw_mul(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    z_qw = (Fraction(0), Fraction(0))
    o_qw = (Fraction(1), Fraction(0))

    # Variables: (y00, y10, y01, yeq, yp, ym) -> 6 vars
    M1_p = {
        (1,0,0,0,0,0): (Fraction(15, 8), Fraction(0)),
        (0,1,0,0,0,0): (Fraction(45, 8), Fraction(0)),
        (0,0,1,0,0,0): (Fraction(45, 8), Fraction(0)),
        (0,0,0,1,0,0): (Fraction(45, 8), Fraction(0)),
        (0,0,0,0,1,0): (Fraction(90, 8), Fraction(0)),
    }
    Ms_p = {
        (1,0,0,0,0,0): (Fraction(3, 8), Fraction(0)),
        (0,1,0,0,0,0): (Fraction(-15, 8), Fraction(0)),
        (0,0,1,0,0,0): (Fraction(-15, 8), Fraction(0)),
        (0,0,0,1,0,0): (Fraction(-15, 8), Fraction(0)),
        (0,0,0,0,1,0): (Fraction(90, 8), Fraction(0)),
    }
    # u_I + u_z: u_z = -15/2 * (2w + 1) * ym = (-15/2 - 15 w) ym
    a_p = {
        (1,0,0,0,0,0): (Fraction(15, 16), Fraction(0)),
        (0,1,0,0,0,0): (Fraction(-15, 16), Fraction(0)),
        (0,0,1,0,0,0): (Fraction(-15, 16), Fraction(0)),
        (0,0,0,1,0,0): (Fraction(-15, 16), Fraction(0)),
        (0,0,0,0,1,0): (Fraction(-90, 16), Fraction(0)),
        (0,0,0,0,0,1): (Fraction(-15, 2), Fraction(-15)),
    }
    d_p = {
        (1,0,0,0,0,0): (Fraction(15, 16), Fraction(0)),
        (0,1,0,0,0,0): (Fraction(-15, 16), Fraction(0)),
        (0,0,1,0,0,0): (Fraction(-15, 16), Fraction(0)),
        (0,0,0,1,0,0): (Fraction(-15, 16), Fraction(0)),
        (0,0,0,0,1,0): (Fraction(-90, 16), Fraction(0)),
        (0,0,0,0,0,1): (Fraction(15, 2), Fraction(15)),
    }
    # ub = 15/4 (yeq + w y10 + (-1 - w) y01)
    b_p = {
        (0,0,0,1,0,0): (Fraction(15, 4), Fraction(0)),
        (0,1,0,0,0,0): (Fraction(0), Fraction(15, 4)),
        (0,0,1,0,0,0): (Fraction(-15, 4), Fraction(-15, 4)),
    }
    # uc = 15/4 (yeq + (-1 - w) y10 + w y01)
    c_p = {
        (0,0,0,1,0,0): (Fraction(15, 4), Fraction(0)),
        (0,1,0,0,0,0): (Fraction(-15, 4), Fraction(-15, 4)),
        (0,0,1,0,0,0): (Fraction(0), Fraction(15, 4)),
    }

    ad = _poly_mul_dict(a_p, d_p, qw_add, qw_mul, z_qw)
    bc = _poly_mul_dict(b_p, c_p, qw_add, qw_mul, z_qw)
    det_p = dict(ad)
    for key, val in bc.items():
        neg_val = (-val[0], -val[1])
        det_p[key] = qw_add(det_p[key], neg_val) if key in det_p else neg_val
    det_p = {key: val for key, val in det_p.items() if val != z_qw}

    pref_poly = _poly_pow_dict(M1_p, m1, 6, qw_add, qw_mul, z_qw, o_qw)
    if ms:
        pref_poly = _poly_mul_dict(pref_poly, _poly_pow_dict(Ms_p, ms, 6, qw_add, qw_mul, z_qw, o_qw), qw_add, qw_mul, z_qw)
    if k:
        pref_poly = _poly_mul_dict(pref_poly, _poly_pow_dict(det_p, k, 6, qw_add, qw_mul, z_qw, o_qw), qw_add, qw_mul, z_qw)

    a_pows = [_poly_pow_dict(a_p, t, 6, qw_add, qw_mul, z_qw, o_qw) for t in range(d_sym + 1)]
    b_pows = [_poly_pow_dict(b_p, t, 6, qw_add, qw_mul, z_qw, o_qw) for t in range(d_sym + 1)]
    c_pows = [_poly_pow_dict(c_p, t, 6, qw_add, qw_mul, z_qw, o_qw) for t in range(d_sym + 1)]
    d_pows = [_poly_pow_dict(d_p, t, 6, qw_add, qw_mul, z_qw, o_qw) for t in range(d_sym + 1)]

    dim = d_sym + 1
    const_mat = [[Fraction(0)] * dim for _ in range(dim)]
    var_mats: dict[int, dict[tuple[int, int], Fraction]] = defaultdict(lambda: defaultdict(Fraction))

    for s in range(dim):
      for r in range(s, dim):
        # Accumulate entry (s, r) polynomial
        entry_poly: dict[tuple[int, ...], tuple[Fraction, Fraction]] = {}
        for p in range(max(0, r + s - d_sym), min(r, s) + 1):
          mult = Fraction(fact(d_sym) // (fact(p) * fact(s - p) * fact(r - p) * fact(d_sym - r - s + p)))
          term = _poly_mul_dict(a_pows[d_sym - r - s + p], b_pows[r - p], qw_add, qw_mul, z_qw)
          term = _poly_mul_dict(term, c_pows[s - p], qw_add, qw_mul, z_qw)
          term = _poly_mul_dict(term, d_pows[p], qw_add, qw_mul, z_qw)
          for key, val in term.items():
            sc = (mult * val[0], mult * val[1])
            entry_poly[key] = qw_add(entry_poly[key], sc) if key in entry_poly else sc
        full_poly = _poly_mul_dict(pref_poly, entry_poly, qw_add, qw_mul, z_qw)

        # Group by canonical d=4 key, discarding odd c_- and distance-vanishing terms
        c_acc = z_qw
        v_acc: dict[int, tuple[Fraction, Fraction]] = defaultdict(lambda: z_qw)
        for ct, coef in full_poly.items():
          c00, c10, c01, ceq, cp, cm = ct
          if cm % 2 == 1:
              continue
          wi = c10 + ceq + cp + cm
          wj = c01 + ceq + cp + cm
          wk = c10 + c01 + cp + cm
          if 0 < wi < delta or 0 < wj < delta or 0 < wk < delta:
              continue
          ck = (c00, tuple(sorted((c10, c01, ceq))), cp, cm)
          if ck in fixed_vals:
              fv = fixed_vals[ck]
              c_acc = qw_add(c_acc, (coef[0] * fv, coef[1] * fv))
          elif ck in free_idx:
              vi = free_idx[ck]
              v_acc[vi] = qw_add(v_acc[vi], coef)

        if c_acc[1] != 0:
            raise RuntimeError(f"Non-rational w-part in W3_d4 const at ({s},{r}): {c_acc}")
        const_mat[s][r] = c_acc[0]
        const_mat[r][s] = c_acc[0]
        for vi, val in v_acc.items():
            if val[1] != 0:
                raise RuntimeError(f"Non-rational w-part in W3_d4 var {vi} at ({s},{r}): {val}")
            if val[0]:
                var_mats[vi][(s, r)] = val[0]
                if s != r:
                    var_mats[vi][(r, s)] = val[0]

    return {
        "label": f"w3_{m1}_{ms}_{mE}_{k}",
        "dim": dim,
        "const": const_mat,
        "vars": {vi: dict(entries) for vi, entries in var_mats.items()},
    }


def build_w3_block_d3(
    n: int,
    m1: int,
    ms: int,
    mE: int,
    k: int,
    sys_data: dict[str, Any],
) -> dict[str, Any]:
    """
    Build the exact congruence-scaled W^(3) block (m1, ms, mE, k) over pure Q for d=3.
    Contracts directly against S_3 x (c_+ <-> c_-) symmetric real variables r_c.
    """
    if m1 + ms + mE != n or k < 0 or 2 * k > mE:
        raise ValueError(f"Invalid W^(3) parameters ({m1},{ms},{mE},{k}) for n={n}")
    d_sym = mE - 2 * k
    delta = n // 2 + 1
    free_idx = {key: idx for idx, key in enumerate(sys_data["free_keys"])}
    fixed_vals = sys_data["fixed_vals"]

    def qw_add(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] + y[0], x[1] + y[1])

    def qw_mul(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    z_qw = (Fraction(0), Fraction(0))
    o_qw = (Fraction(1), Fraction(0))

    # Variables: (y00, y10, y01, yeq, yopp, yp, ym) -> 7 vars
    # Wait: eta_1 = -w^2 = e^{i*pi/3} has order 6 (eta_1^3 = -1), so we keep exact w / w^2
    # factors on yp / ym inside the site matrices (matching z_+ = w y_+, z_- = w^2 y_-)
    # and multiply globally by eta_{(cp - cm) % 3} after polynomial expansion.
    M1_p = {
        (1,0,0,0,0,0,0): (Fraction(20, 9), Fraction(0)),
        (0,1,0,0,0,0,0): (Fraction(40, 9), Fraction(0)),
        (0,0,1,0,0,0,0): (Fraction(40, 9), Fraction(0)),
        (0,0,0,1,0,0,0): (Fraction(40, 9), Fraction(0)),
        (0,0,0,0,1,0,0): (Fraction(16, 9), Fraction(0)),
        (0,0,0,0,0,1,0): (Fraction(0), Fraction(-24, 9)),         # -24/9 * w
        (0,0,0,0,0,0,1): (Fraction(24, 9), Fraction(24, 9)),     # -24/9 * w^2 = 24/9 + 24/9*w
    }
    Ms_p = {
        (1,0,0,0,0,0,0): (Fraction(2, 9), Fraction(0)),
        (0,1,0,0,0,0,0): (Fraction(-8, 9), Fraction(0)),
        (0,0,1,0,0,0,0): (Fraction(-8, 9), Fraction(0)),
        (0,0,0,1,0,0,0): (Fraction(-8, 9), Fraction(0)),
        (0,0,0,0,1,0,0): (Fraction(16, 9), Fraction(0)),
        (0,0,0,0,0,1,0): (Fraction(0), Fraction(-24, 9)),         # -24/9 * w
        (0,0,0,0,0,0,1): (Fraction(24, 9), Fraction(24, 9)),     # -24/9 * w^2
    }
    diag_base = {
        (1,0,0,0,0,0,0): (Fraction(8, 9), Fraction(0)),
        (0,1,0,0,0,0,0): (Fraction(-8, 9), Fraction(0)),
        (0,0,1,0,0,0,0): (Fraction(-8, 9), Fraction(0)),
        (0,0,0,1,0,0,0): (Fraction(-8, 9), Fraction(0)),
        (0,0,0,0,1,0,0): (Fraction(-8, 9), Fraction(0)),
    }
    a_p = dict(diag_base)
    a_p[(0,0,0,0,0,1,0)] = (Fraction(0), Fraction(16, 3))         # (16/3) * w
    a_p[(0,0,0,0,0,0,1)] = (Fraction(8, 3), Fraction(8, 3))      # (-8/3) * w^2 = 8/3 + 8/3*w
    d_p = dict(diag_base)
    d_p[(0,0,0,0,0,1,0)] = (Fraction(0), Fraction(-8, 3))         # (-8/3) * w
    d_p[(0,0,0,0,0,0,1)] = (Fraction(-16, 3), Fraction(-16, 3))   # (16/3) * w^2 = -16/3 - 16/3*w

    b_p = {
        (0,1,0,0,0,0,0): (Fraction(0), Fraction(8, 3)),
        (0,0,1,0,0,0,0): (Fraction(-8, 3), Fraction(-8, 3)),
        (0,0,0,1,0,0,0): (Fraction(8, 3), Fraction(0)),
    }
    c_p = {
        (0,1,0,0,0,0,0): (Fraction(-8, 3), Fraction(-8, 3)),
        (0,0,1,0,0,0,0): (Fraction(0), Fraction(8, 3)),
        (0,0,0,1,0,0,0): (Fraction(8, 3), Fraction(0)),
    }

    ad = _poly_mul_dict(a_p, d_p, qw_add, qw_mul, z_qw)
    bc = _poly_mul_dict(b_p, c_p, qw_add, qw_mul, z_qw)
    det_p = dict(ad)
    for key, val in bc.items():
        neg_val = (-val[0], -val[1])
        det_p[key] = qw_add(det_p[key], neg_val) if key in det_p else neg_val
    det_p = {key: val for key, val in det_p.items() if val != z_qw}

    pref_poly = _poly_pow_dict(M1_p, m1, 7, qw_add, qw_mul, z_qw, o_qw)
    if ms:
        pref_poly = _poly_mul_dict(pref_poly, _poly_pow_dict(Ms_p, ms, 7, qw_add, qw_mul, z_qw, o_qw), qw_add, qw_mul, z_qw)
    if k:
        pref_poly = _poly_mul_dict(pref_poly, _poly_pow_dict(det_p, k, 7, qw_add, qw_mul, z_qw, o_qw), qw_add, qw_mul, z_qw)

    a_pows = [_poly_pow_dict(a_p, t, 7, qw_add, qw_mul, z_qw, o_qw) for t in range(d_sym + 1)]
    b_pows = [_poly_pow_dict(b_p, t, 7, qw_add, qw_mul, z_qw, o_qw) for t in range(d_sym + 1)]
    c_pows = [_poly_pow_dict(c_p, t, 7, qw_add, qw_mul, z_qw, o_qw) for t in range(d_sym + 1)]
    d_pows = [_poly_pow_dict(d_p, t, 7, qw_add, qw_mul, z_qw, o_qw) for t in range(d_sym + 1)]

    dim = d_sym + 1
    const_mat = [[Fraction(0)] * dim for _ in range(dim)]
    var_mats: dict[int, dict[tuple[int, int], Fraction]] = defaultdict(lambda: defaultdict(Fraction))

    for s in range(dim):
      for r in range(s, dim):
        entry_poly: dict[tuple[int, ...], tuple[Fraction, Fraction]] = {}
        for p in range(max(0, r + s - d_sym), min(r, s) + 1):
          mult = Fraction(fact(d_sym) // (fact(p) * fact(s - p) * fact(r - p) * fact(d_sym - r - s + p)))
          term = _poly_mul_dict(a_pows[d_sym - r - s + p], b_pows[r - p], qw_add, qw_mul, z_qw)
          term = _poly_mul_dict(term, c_pows[s - p], qw_add, qw_mul, z_qw)
          term = _poly_mul_dict(term, d_pows[p], qw_add, qw_mul, z_qw)
          for key, val in term.items():
            sc = (mult * val[0], mult * val[1])
            entry_poly[key] = qw_add(entry_poly[key], sc) if key in entry_poly else sc
        full_poly = _poly_mul_dict(pref_poly, entry_poly, qw_add, qw_mul, z_qw)

        eta_qw = [
            (Fraction(1), Fraction(0)),    # eta_0 = 1
            (Fraction(1), Fraction(1)),    # eta_1 = -w^2 = 1 + w
            (Fraction(0), Fraction(-1)),   # eta_2 = -w
        ]
        c_acc = z_qw
        v_acc: dict[int, tuple[Fraction, Fraction]] = defaultdict(lambda: z_qw)
        for ct, coef in full_poly.items():
          c00, c10, c01, ceq, copp, cp, cm = ct
          wi = c10 + ceq + copp + cp + cm
          wj = c01 + ceq + copp + cp + cm
          wk = c10 + c01 + copp + cp + cm
          if 0 < wi < delta or 0 < wj < delta or 0 < wk < delta:
              continue
          coef_g = qw_mul(coef, eta_qw[(cp - cm) % 3])
          ck = (c00, tuple(sorted((c10, c01, ceq))), copp, tuple(sorted((cp, cm))))
          if ck in fixed_vals:
              fv = fixed_vals[ck]
              c_acc = qw_add(c_acc, (coef_g[0] * fv, coef_g[1] * fv))
          elif ck in free_idx:
              vi = free_idx[ck]
              v_acc[vi] = qw_add(v_acc[vi], coef_g)

        if c_acc[1] != 0:
            raise RuntimeError(f"Non-rational w-part in W3_d3 const at ({s},{r}): {c_acc}")
        const_mat[s][r] = c_acc[0]
        const_mat[r][s] = c_acc[0]
        for vi, val in v_acc.items():
            if val[1] != 0:
                raise RuntimeError(f"Non-rational w-part in W3_d3 var {vi} at ({s},{r}): {val}")
            if val[0]:
                var_mats[vi][(s, r)] = val[0]
                if s != r:
                    var_mats[vi][(r, s)] = val[0]

    return {
        "label": f"w3_{m1}_{ms}_{mE}_{k}",
        "dim": dim,
        "const": const_mat,
        "vars": {vi: dict(entries) for vi, entries in var_mats.items()},
    }


if __name__ == "__main__":
    for n, d in [(6, 2), (7, 2), (4, 4), (6, 4), (8, 4)]:
        sys_data = build_system_d2(n) if d == 2 else build_system_d4(n)
        print(f"({n},{d}): free_vars={len(sys_data['free_keys'])}, eq_rows={len(sys_data['eq_rows'])}, blocks={len(sys_data['blocks'])}, S_0={sys_data['S_k'][0]}")
