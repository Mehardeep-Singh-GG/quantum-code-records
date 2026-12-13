#!/usr/bin/env python3
"""
Independent Clean-Room Verifier for Type D Certificates (exact_algebraic_tensor).

Zero shared code with compute/unitary4/ or compute/mds/.
Strictly rejects ANY floating-point numbers in the JSON input (via parse_float hook).
Verifies:
  1. Minimal polynomial m_alpha(x) in Q[x] is irreducible via sympy.
  2. Complex conjugation on Q(alpha) (or Q(alpha) + i*Q(alpha) when components="real_imag")
     is a genuine field involution matching the specified root embedding.
  3. No duplicate tensor index tuples; exact squared norm sum |c_I|^2 == d^k * D_norm > 0.
  4. For ALL (n choose floor(n/2)) balanced cuts A, exact sparse symbolic matrix product
     M_A * M_A^dagger == D_norm * I_{d^k} with ZERO exact residual.
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath
import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.polytools import Poly


def reject_float(s: str) -> Any:
    raise ValueError(f"Floating-point literal '{s}' strictly forbidden in exact algebraic certificate")


def parse_frac(val: Any, allow_decimal: bool = False) -> Fraction:
    if isinstance(val, bool):
        raise ValueError(f"Boolean {val} is not a rational")
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        s = val.strip()
        if not allow_decimal and ("." in s or "e" in s.lower()):
            raise ValueError(f"Decimal/scientific notation '{s}' forbidden; use exact int or 'p/q'")
        return Fraction(s)
    raise ValueError(f"Expected int or exact rational string, got {type(val).__name__}: {val}")


class NumberFieldExact:
    """
    Exact arithmetic in K = Q[x]/(m_alpha(x)), optionally extended by i = sqrt(-1)
    if components == "real_imag" (so elements are (re, im) in K x K with K subset R).
    """

    def __init__(
        self,
        min_poly_raw: list[Any],
        real_imag: bool,
        conj_alpha_raw: list[Any] | None = None,
        alpha_approx: Any = None,
    ) -> None:
        coeffs = [parse_frac(c) for c in min_poly_raw]
        while len(coeffs) > 1 and coeffs[-1] == 0:
            coeffs.pop()
        self.deg = len(coeffs) - 1
        if self.deg < 1:
            raise ValueError("min_poly must have degree >= 1")

        # Normalize to monic in Q[x]
        lc = coeffs[-1]
        self.mod_poly = [c / lc for c in coeffs]

        x = sp.Symbol("x")
        sp_expr = sum(sp.Rational(c.numerator, c.denominator) * (x ** i) for i, c in enumerate(self.mod_poly))
        sp_poly = Poly(sp_expr, x, domain=QQ)
        if sp_poly.degree() != self.deg or not sp_poly.is_irreducible:
            raise ValueError(f"min_poly {sp_poly} is NOT irreducible over Q")

        self.sp_poly = sp_poly
        self.real_imag = real_imag
        self.zero_k = tuple([Fraction(0)] * self.deg)
        self.one_k = tuple([Fraction(1)] + [Fraction(0)] * (self.deg - 1))

        # Verify embedding via mpmath at 60 decimal digits
        mpmath.mp.dps = 60
        poly_desc = [mpmath.mpf(c.numerator) / mpmath.mpf(c.denominator) for c in reversed(self.mod_poly)]

        if real_imag:
            # Verify m_alpha has a real root (matching alpha_approx if deg > 1)
            roots = mpmath.polyroots(poly_desc, maxsteps=200, extraprec=40)
            real_roots = [r.real for r in roots if abs(r.imag) < mpmath.mpf("1e-40")]
            if not real_roots:
                raise ValueError("real_imag=True requires min_poly to have at least one real root")
            if self.deg == 1:
                self.alpha_num = mpmath.mpc(real_roots[0])
            else:
                if alpha_approx is None:
                    raise ValueError("alpha_approx required when real_imag=True and deg > 1")
                approx_val = parse_frac(alpha_approx, allow_decimal=True) if isinstance(alpha_approx, (int, str)) else None
                if approx_val is None:
                    raise ValueError("alpha_approx must be rational string/int")
                target = mpmath.mpf(approx_val.numerator) / mpmath.mpf(approx_val.denominator)
                best = min(real_roots, key=lambda r: abs(r - target))
                if abs(best - target) > mpmath.mpf("1e-4"):
                    raise ValueError(f"alpha_approx={alpha_approx} does not match any real root of min_poly")
                self.alpha_num = mpmath.mpc(best)
            self._conj_basis = None
        else:
            # Complex field Q(alpha): must supply conj_alpha and alpha_approx = [re_str, im_str]
            if conj_alpha_raw is None or alpha_approx is None:
                raise ValueError("Complex field mode requires conj_alpha and alpha_approx=[re, im]")
            if not (isinstance(alpha_approx, list) and len(alpha_approx) == 2):
                raise ValueError("alpha_approx must be [re_str, im_str] in complex field mode")
            re_a = parse_frac(alpha_approx[0], allow_decimal=True)
            im_a = parse_frac(alpha_approx[1], allow_decimal=True)
            target = mpmath.mpc(
                mpmath.mpf(re_a.numerator) / re_a.denominator,
                mpmath.mpf(im_a.numerator) / im_a.denominator,
            )
            roots = mpmath.polyroots(poly_desc, maxsteps=200, extraprec=40)
            best = min(roots, key=lambda r: abs(r - target))
            if abs(best - target) > mpmath.mpf("1e-4"):
                raise ValueError("alpha_approx does not match any root of min_poly")
            self.alpha_num = best

            conj_alpha = self._norm_k(conj_alpha_raw)
            # Check algebraic validity: min_poly(conj_alpha) == 0 in K
            val = self.zero_k
            for c in reversed(self.mod_poly):
                val = self._add_k(self._mul_k(val, conj_alpha), self._from_frac_k(c))
            if val != self.zero_k:
                raise ValueError("conj_alpha is NOT a root of min_poly in Q(alpha)")

            # Precompute conj(alpha^r) for r = 0..deg-1
            self._conj_basis = []
            cur = self.one_k
            for _ in range(self.deg):
                self._conj_basis.append(cur)
                cur = self._mul_k(cur, conj_alpha)

            # Check algebraic involution: conj(conj(alpha)) == alpha
            alpha_k = tuple([Fraction(0), Fraction(1)] + [Fraction(0)] * (self.deg - 2)) if self.deg > 1 else self._from_frac_k(-self.mod_poly[0])
            if self._conj_k(conj_alpha) != alpha_k:
                raise ValueError("conj_alpha does not define an involution (conj(conj(alpha)) != alpha)")

            # Check numerical consistency with complex conjugation of alpha_num
            conj_eval = sum(
                (mpmath.mpf(c.numerator) / c.denominator) * (best ** r)
                for r, c in enumerate(conj_alpha)
            )
            if abs(conj_eval - mpmath.conj(best)) > mpmath.mpf("1e-30"):
                raise ValueError("conj_alpha does not match actual complex conjugate of embedded root")

    def _from_frac_k(self, q: Fraction) -> tuple[Fraction, ...]:
        return tuple([q] + [Fraction(0)] * (self.deg - 1))

    def _norm_k(self, vec: Any) -> tuple[Fraction, ...]:
        if isinstance(vec, (int, str)):
            return self._from_frac_k(parse_frac(vec))
        if not isinstance(vec, list) or len(vec) != self.deg:
            raise ValueError(f"Expected length-{self.deg} coefficient list, got {vec}")
        return tuple(parse_frac(c) for c in vec)

    def _add_k(self, a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        return tuple(x + y for x, y in zip(a, b))

    def _sub_k(self, a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        return tuple(x - y for x, y in zip(a, b))

    def _neg_k(self, a: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        return tuple(-x for x in a)

    def _mul_k(self, a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        d = self.deg
        prod = [Fraction(0)] * (2 * d - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        prod[i + j] += ai * bj
        mod_p = self.mod_poly
        for k in range(2 * d - 2, d - 1, -1):
            ck = prod[k]
            if ck:
                for i in range(d):
                    prod[k - d + i] -= ck * mod_p[i]
            prod[k] = Fraction(0)
        return tuple(prod[:d])

    def _conj_k(self, a: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        assert self._conj_basis is not None
        out = [Fraction(0)] * self.deg
        for r, ar in enumerate(a):
            if ar:
                cb = self._conj_basis[r]
                for i in range(self.deg):
                    out[i] += ar * cb[i]
        return tuple(out)

    def zero(self) -> Any:
        return (self.zero_k, self.zero_k) if self.real_imag else self.zero_k

    def from_raw(self, raw: Any) -> Any:
        if self.real_imag:
            if isinstance(raw, dict) and "re" in raw and "im" in raw:
                return (self._norm_k(raw["re"]), self._norm_k(raw["im"]))
            if isinstance(raw, list) and len(raw) == 2:
                if isinstance(raw[0], list) and isinstance(raw[1], list):
                    return (self._norm_k(raw[0]), self._norm_k(raw[1]))
                if self.deg == 1 and isinstance(raw[0], (int, str)) and isinstance(raw[1], (int, str)):
                    return (self._norm_k(raw[0]), self._norm_k(raw[1]))
            # Real element only
            return (self._norm_k(raw), self.zero_k)
        return self._norm_k(raw)

    def add(self, a: Any, b: Any) -> Any:
        if self.real_imag:
            return (self._add_k(a[0], b[0]), self._add_k(a[1], b[1]))
        return self._add_k(a, b)

    def sub(self, a: Any, b: Any) -> Any:
        if self.real_imag:
            return (self._sub_k(a[0], b[0]), self._sub_k(a[1], b[1]))
        return self._sub_k(a, b)

    def mul(self, a: Any, b: Any) -> Any:
        if self.real_imag:
            ar, ai = a
            br, bi = b
            re = self._sub_k(self._mul_k(ar, br), self._mul_k(ai, bi))
            im = self._add_k(self._mul_k(ar, bi), self._mul_k(ai, br))
            return (re, im)
        return self._mul_k(a, b)

    def conj(self, a: Any) -> Any:
        if self.real_imag:
            return (a[0], self._neg_k(a[1]))
        return self._conj_k(a)

    def to_mpmath(self, a: Any) -> mpmath.mpc:
        def eval_k(v: tuple[Fraction, ...]) -> mpmath.mpc:
            return sum((mpmath.mpf(c.numerator) / c.denominator) * (self.alpha_num ** r) for r, c in enumerate(v))

        if self.real_imag:
            return eval_k(a[0]) + mpmath.j * eval_k(a[1])
        return eval_k(a)


def verify_certificate(path: Path) -> tuple[bool, dict[str, Any]]:
    t0 = time.perf_counter()
    raw_text = path.read_text()
    data = json.loads(raw_text, parse_float=reject_float)

    ctype = data.get("type") or data.get("cert_type")
    if ctype != "exact_algebraic_tensor":
        return False, {"error": f"Expected type exact_algebraic_tensor, got {ctype}"}

    n = int(data["n"])
    d = int(data["d"])
    k = n // 2
    dk = d ** k

    real_imag = bool(data.get("real_imag", data.get("components") == "real_imag"))
    nf = NumberFieldExact(
        min_poly_raw=data["min_poly"],
        real_imag=real_imag,
        conj_alpha_raw=data.get("conj_alpha"),
        alpha_approx=data.get("alpha_approx"),
    )

    D_norm = nf.from_raw(data["norm_denom"])
    D_num = nf.to_mpmath(D_norm)
    if abs(D_num.imag) > mpmath.mpf("1e-40") or D_num.real <= mpmath.mpf("1e-40"):
        return False, {"error": f"norm_denom must be strictly positive real, got {D_num}"}

    entries_raw = data["entries"]
    if not entries_raw:
        return False, {"error": "Empty tensor entries"}

    entries: list[tuple[tuple[int, ...], Any]] = []
    seen_idx = set()
    zero_val = nf.zero()
    sq_norm = zero_val

    for item in entries_raw:
        if len(item) != 2:
            return False, {"error": f"Invalid entry {item}"}
        idx_tup = tuple(int(x) for x in item[0])
        if len(idx_tup) != n or any(x < 0 or x >= d for x in idx_tup):
            return False, {"error": f"Index tuple out of range: {idx_tup}"}
        if idx_tup in seen_idx:
            return False, {"error": f"Duplicate tensor index tuple: {idx_tup}"}
        seen_idx.add(idx_tup)
        val = nf.from_raw(item[1])
        if val != zero_val:
            entries.append((idx_tup, val))
            sq_norm = nf.add(sq_norm, nf.mul(val, nf.conj(val)))

    expected_sq = nf.mul(D_norm, nf.from_raw(dk))
    if sq_norm != expected_sq:
        return False, {"error": "Total squared norm != d^k * norm_denom"}

    # Precompute powers of d for fast row/col integer packing
    cuts_checked = 0
    for A in itertools.combinations(range(n), k):
        A_set = set(A)
        T = [j for j in range(n) if j not in A_set]

        # Group entries by column index c in [0, d^(n-k)) -> list of (row_r, val)
        col_buckets: dict[int, list[tuple[int, Any]]] = defaultdict(list)
        a_weights = [d ** (k - 1 - pos) for pos in range(k)]
        t_weights = [d ** (len(T) - 1 - pos) for pos in range(len(T))]

        for idx_tup, val in entries:
            r = sum(idx_tup[A[pos]] * a_weights[pos] for pos in range(k))
            c = sum(idx_tup[T[pos]] * t_weights[pos] for pos in range(len(T)))
            col_buckets[c].append((r, val))

        # Accumulate M_A * M_A^dagger sparsely over shared columns
        gram: dict[tuple[int, int], Any] = {}
        for col_items in col_buckets.values():
            m = len(col_items)
            for i in range(m):
                r1, v1 = col_items[i]
                for j in range(i, m):
                    r2, v2 = col_items[j]
                    key = (r1, r2) if r1 <= r2 else (r2, r1)
                    prod = nf.mul(v1, nf.conj(v2)) if r1 <= r2 else nf.mul(v2, nf.conj(v1))
                    if key in gram:
                        gram[key] = nf.add(gram[key], prod)
                    else:
                        gram[key] = prod

        # Check all diagonal entries equal D_norm and all off-diagonal entries equal 0
        for r in range(dk):
            if gram.get((r, r), zero_val) != D_norm:
                return False, {"error": f"Diagonal mismatch on cut A={A}, row={r}"}
        for (r1, r2), val in gram.items():
            if r1 != r2 and val != zero_val:
                return False, {"error": f"Nonzero off-diagonal ({r1},{r2}) on cut A={A}"}

        cuts_checked += 1

    elapsed = time.perf_counter() - t0
    return True, {
        "status": "PASS",
        "n": n,
        "d": d,
        "k": k,
        "field_degree": nf.deg,
        "real_imag": real_imag,
        "nnz": len(entries),
        "cuts_checked": cuts_checked,
        "elapsed_sec": round(elapsed, 4),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Clean-room Type D (exact_algebraic_tensor) verifier")
    parser.add_argument("cert_path", type=Path)
    args = parser.parse_args()

    ok, info = verify_certificate(args.cert_path)
    print(json.dumps(info, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
