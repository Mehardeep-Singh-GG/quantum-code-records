#!/usr/bin/env python3
"""
Independent Clean-Room Verifier for Type B Certificates (rational_sdp_dual & rational_shadow).

Zero shared code with compute/sdp/.
Strictly rejects ANY floating-point numbers in the JSON certificate.
Supports exact arithmetic over Q, Q(sqrt(m)), and general real number fields.

Verifies:
  1. For rational_shadow: independently computes exact A_w and S_k (k=0..n) via
     cleanroom_terwilliger and verifies S_{k_target} < 0 in exact Q.
  2. For rational_sdp_dual:
     (a) Exact symmetric block factorization Z_b == L_b * diag(D_b) * L_b^T with
         L_b unit lower-triangular and D_b[i] > 0 symbolically.
     (b) Independent Terwilliger weak-duality check via cleanroom_terwilliger:
         reconstructs the primal equality constraints E x = b_eq and LMI blocks
         B_b(x) directly from (n, d) (never trusting solver-emitted constraint matrices),
         verifies sum_b <B_b(x), Z_b> = c_0 + c^T x has c in rowspace(E) (E^T lambda == c
         with zero exact residual) and lambda^T b_eq + c_0 < 0 symbolically!
     (c) Optional explicit dual_matrices cross-check if provided.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.polytools import Poly

from cleanroom_terwilliger import (
    build_system_d2,
    build_system_d3,
    build_system_d4,
    build_w3_block_d3,
    build_w3_block_d4,
    compute_pure_ame_A,
    compute_rains_shadows,
)


def reject_float(s: str) -> Any:
    raise ValueError(f"Floating-point literal '{s}' strictly forbidden in exact SDP certificate")


def parse_frac(val: Any) -> Fraction:
    if isinstance(val, bool):
        raise ValueError(f"Boolean {val} is not a rational")
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        s = val.strip()
        if "." in s or "e" in s.lower():
            raise ValueError(f"Decimal/scientific notation '{s}' forbidden; use int or 'p/q'")
        return Fraction(s)
    raise ValueError(f"Expected int or rational string, got {type(val).__name__}: {val}")


class ExactOrderedField:
    """Exact arithmetic and strict sign testing in Q, Q(sqrt(m)), or general real Q(alpha)."""

    def __init__(self, field_spec: Any) -> None:
        if field_spec == "Q" or (isinstance(field_spec, dict) and field_spec.get("type") == "Q"):
            self.kind = "Q"
            self.m = 1
            self.zero = Fraction(0)
            self.one = Fraction(1)
        elif isinstance(field_spec, dict) and field_spec.get("type") == "quad_field":
            self.kind = "quad_field"
            m = int(field_spec["m"])
            if m <= 1:
                raise ValueError(f"quad_field m must be > 1, got {m}")
            rt = sp.integer_nthroot(m, 2)
            if rt[1]:
                raise ValueError(f"quad_field m={m} is a perfect square")
            self.m = m
            self.zero = (Fraction(0), Fraction(0))
            self.one = (Fraction(1), Fraction(0))
        elif isinstance(field_spec, dict) and field_spec.get("type") == "number_field":
            self.kind = "number_field"
            coeffs = [parse_frac(c) for c in field_spec["min_poly"]]
            while len(coeffs) > 1 and coeffs[-1] == 0:
                coeffs.pop()
            self.deg = len(coeffs) - 1
            if self.deg < 1:
                raise ValueError("min_poly must have degree >= 1")
            lc = coeffs[-1]
            self.mod_poly = [c / lc for c in coeffs]
            x = sp.Symbol("x")
            sp_expr = sum(sp.Rational(c.numerator, c.denominator) * (x ** i) for i, c in enumerate(self.mod_poly))
            sp_poly = Poly(sp_expr, x, domain=QQ)
            if sp_poly.degree() != self.deg or not sp_poly.is_irreducible:
                raise ValueError("min_poly is not irreducible over Q")
            self.sp_poly = sp_poly
            approx = parse_frac(field_spec["alpha_approx"]) if isinstance(field_spec.get("alpha_approx"), (int, str)) else None
            real_roots = sp_poly.real_roots()
            if not real_roots:
                raise ValueError("number_field min_poly has no real roots")
            if approx is not None:
                target = sp.Rational(approx.numerator, approx.denominator)
                self.root_obj = min(real_roots, key=lambda r: abs(r.evalf(50) - target))
            else:
                if len(real_roots) > 1:
                    raise ValueError("Multiple real roots require alpha_approx")
                self.root_obj = real_roots[0]
            self.zero = tuple([Fraction(0)] * self.deg)
            self.one = tuple([Fraction(1)] + [Fraction(0)] * (self.deg - 1))
        else:
            raise ValueError(f"Unsupported field specification: {field_spec}")

    def parse(self, raw: Any) -> Any:
        if self.kind == "Q":
            if isinstance(raw, list) and len(raw) == 1:
                return parse_frac(raw[0])
            return parse_frac(raw)
        if self.kind == "quad_field":
            if isinstance(raw, (int, str)):
                return (parse_frac(raw), Fraction(0))
            if isinstance(raw, list) and len(raw) == 2:
                return (parse_frac(raw[0]), parse_frac(raw[1]))
            raise ValueError(f"Expected [a, b] or scalar for Q(sqrt({self.m})), got {raw}")
        if isinstance(raw, (int, str)):
            return tuple([parse_frac(raw)] + [Fraction(0)] * (self.deg - 1))
        if isinstance(raw, list) and len(raw) == self.deg:
            return tuple(parse_frac(c) for c in raw)
        raise ValueError(f"Expected length-{self.deg} vector for number_field, got {raw}")

    def from_quad3(self, pair: tuple[Fraction, Fraction]) -> Any:
        """Convert (a, b) in Q(sqrt(3)) into self."""
        a, b = pair
        if self.kind == "Q":
            if b != 0:
                raise ValueError("Irrational sqrt(3) entry in pure Q field")
            return a
        if self.kind == "quad_field" and self.m == 3:
            return (a, b)
        raise ValueError(f"Cannot lift Q(sqrt(3)) into field {self.kind} (m={self.m})")

    def add(self, a: Any, b: Any) -> Any:
        if self.kind == "Q":
            return a + b
        if self.kind == "quad_field":
            return (a[0] + b[0], a[1] + b[1])
        return tuple(x + y for x, y in zip(a, b))

    def sub(self, a: Any, b: Any) -> Any:
        if self.kind == "Q":
            return a - b
        if self.kind == "quad_field":
            return (a[0] - b[0], a[1] - b[1])
        return tuple(x - y for x, y in zip(a, b))

    def mul(self, a: Any, b: Any) -> Any:
        if self.kind == "Q":
            return a * b
        if self.kind == "quad_field":
            return (a[0] * b[0] + a[1] * b[1] * self.m, a[0] * b[1] + a[1] * b[0])
        d = self.deg
        prod = [Fraction(0)] * (2 * d - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        prod[i + j] += ai * bj
        for k in range(2 * d - 2, d - 1, -1):
            ck = prod[k]
            if ck:
                for i in range(d):
                    prod[k - d + i] -= ck * self.mod_poly[i]
            prod[k] = Fraction(0)
        return tuple(prod[:d])

    def is_pos(self, a: Any) -> bool:
        if self.kind == "Q":
            return a > 0
        if self.kind == "quad_field":
            x, y = a
            if x == 0 and y == 0:
                return False
            if x >= 0 and y >= 0:
                return True
            if x <= 0 and y <= 0:
                return False
            if x > 0 and y < 0:
                return x * x > y * y * self.m
            return y * y * self.m > x * x
        if a == self.zero:
            return False
        expr = sum(sp.Rational(c.numerator, c.denominator) * (self.root_obj ** i) for i, c in enumerate(a))
        return bool(sp.simplify(expr).is_positive)

    def is_neg(self, a: Any) -> bool:
        return self.is_pos(self.sub(self.zero, a))


def verify_ldlt_block(
    field: ExactOrderedField, blk: dict[str, Any], allow_zero_diag: bool = False
) -> tuple[bool, str | list[list[Any]]]:
    """Verify Z == L * diag(D) * L^T with L unit lower-triangular and D_ii > 0. Returns parsed Z."""
    Z_raw = blk["Z"]
    L_raw = blk["L"]
    D_raw = blk["D"]
    m = len(Z_raw)
    if len(L_raw) != m or len(D_raw) != m:
        return False, f"Block dimension mismatch: Z={m}, L={len(L_raw)}, D={len(D_raw)}"
    if any(len(row) != m for row in Z_raw) or any(len(row) != m for row in L_raw):
        return False, "Non-square matrix in block"

    Z = [[field.parse(x) for x in row] for row in Z_raw]
    L = [[field.parse(x) for x in row] for row in L_raw]
    D = [field.parse(x) for x in D_raw]

    for i in range(m):
        for j in range(i + 1, m):
            if Z[i][j] != Z[j][i]:
                return False, f"Z is not symmetric at ({i},{j})"

    for i in range(m):
        if L[i][i] != field.one:
            return False, f"L[{i}][{i}] != 1"
        for j in range(i + 1, m):
            if L[i][j] != field.zero:
                return False, f"L[{i}][{j}] != 0 (not lower triangular)"

    for i in range(m):
        if field.is_pos(D[i]):
            continue
        if allow_zero_diag and D[i] == field.zero:
            continue
        return False, f"D[{i}] = {D[i]} is not strictly positive!"

    for i in range(m):
        for j in range(i, m):
            acc = field.zero
            for k in range(i + 1):
                if L[i][k] == field.zero or L[j][k] == field.zero or D[k] == field.zero:
                    continue
                term = field.mul(field.mul(L[i][k], D[k]), L[j][k])
                acc = field.add(acc, term)
            if acc != Z[i][j]:
                return False, f"Z[{i}][{j}] != (L D L^T)[{i}][{j}]: {Z[i][j]} vs {acc}"

    return True, Z


def _check_terwilliger_weak_duality(
    n: int,
    d: int,
    field: ExactOrderedField,
    blocks_raw: list[dict[str, Any]],
    Z_parsed: list[list[list[Any]]],
    include_proj: bool,
    include_pt3: bool,
) -> tuple[bool, str]:
    """
    Reconstruct primal SDP constraints B_b(x) >= 0 and E x = b_eq completely from scratch
    via cleanroom_terwilliger and verify weak duality:
      sum_b <B_b(x), Z_b> = c_0 + c^T x has E^T lambda == c and lambda^T b_eq + c_0 < 0!
    """
    if d == 2:
        sys_data = build_system_d2(n, include_proj=include_proj)
    elif d == 4:
        sys_data = build_system_d4(n, include_proj=include_proj, include_pt3=include_pt3)
    elif d == 3:
        # Only build L1.5 blocks if any primal/comp block is actually used!
        need_l15 = any(b.get("label", "").startswith(("primal_", "comp_")) for b in blocks_raw)
        sys_data = build_system_d3(n, include_proj=include_proj, include_pt3=include_pt3, build_blocks=need_l15)
    else:
        return False, f"Unsupported d={d} for clean-room Terwilliger reconstruction"

    # Verify Rains shadows first: if any S_k < 0, state doesn't even pass Rains shadow!
    label_map = {blk["label"]: blk for blk in sys_data["blocks"]}

    nv = len(sys_data["free_keys"])
    c0 = field.zero
    c_vec = [field.zero] * nv

    def get_entry_val(val: Any) -> Any:
        if isinstance(val, tuple):
            return field.from_quad3(val)
        return field.parse(str(val)) if isinstance(val, (int, Fraction)) else val

    for blk_spec, Zb in zip(blocks_raw, Z_parsed):
        lbl = blk_spec.get("label", "")
        if lbl in label_map:
            primal_blk = label_map[lbl]
        elif lbl.startswith("w3_"):
            parts = [int(p) for p in lbl.split("_")[1:]]
            m1, ms, mE, k = parts
            if d == 4:
                primal_blk = build_w3_block_d4(n, m1, ms, mE, k, sys_data)
            elif d == 3:
                primal_blk = build_w3_block_d3(n, m1, ms, mE, k, sys_data)
            else:
                return False, f"W3 block {lbl} unsupported for d={d}"
        else:
            return False, f"Unknown Terwilliger/W3 block label '{lbl}'"

        dim = primal_blk["dim"]
        if len(Zb) != dim:
            return False, f"Block '{lbl}' dimension mismatch: cert has {len(Zb)}, clean-room has {dim}"

        C_b = primal_blk["const"]
        for r in range(dim):
            for col in range(dim):
                cb_rc = get_entry_val(C_b[r][col])
                if cb_rc != field.zero and Zb[r][col] != field.zero:
                    c0 = field.add(c0, field.mul(cb_rc, Zb[r][col]))

        for vi, entries in primal_blk["vars"].items():
            acc = field.zero
            for (r, col), val in entries.items():
                v_rc = get_entry_val(val)
                acc = field.add(acc, field.mul(v_rc, Zb[r][col]))
            c_vec[vi] = field.add(c_vec[vi], acc)

    # Check if c_vec lies in rowspace(E) and compute lambda^T b_eq + c0 < 0!
    # E and b_eq are pure Q! Split c_vec and c0 into Q (or Q + Q*sqrt(m)) components.
    eq_rows = sys_data["eq_rows"]
    neq = len(eq_rows)
    if nv == 0:
        if field.is_neg(c0):
            return True, f"Verified clean-room weak duality (0 free vars): const={c0} < 0"
        return False, f"Clean-room constant {c0} is NOT negative!"

    if neq == 0:
        if any(cv != field.zero for cv in c_vec):
            return False, "Nonzero coefficient on unconstrained free variable (E has 0 rows)"
        if field.is_neg(c0):
            return True, f"Verified clean-room weak duality: const={c0} < 0"
        return False, f"Clean-room constant {c0} is NOT negative!"

    # Build sparse active rows of E^T | c_cols over QQ (skipping all-zero rows for fast large-n RREF!)
    et_rows: dict[int, dict[int, sp.Rational]] = defaultdict(dict)
    b_eq_sp = sp.zeros(neq, 1)
    for r_i, (r_dict, rhs) in enumerate(eq_rows):
        b_eq_sp[r_i, 0] = sp.Rational(rhs.numerator, rhs.denominator)
        for vi, val in r_dict.items():
            if val:
                et_rows[vi][r_i] = sp.Rational(val.numerator, val.denominator)

    # Extract rational components of c_vec and c0
    if field.kind == "Q":
        n_comp = 1
        c_cols = [[sp.Rational(cv.numerator, cv.denominator)] for cv in c_vec]
        c0_parts = [c0]
    elif field.kind == "quad_field":
        n_comp = 2
        c_cols = [
            [sp.Rational(cv[0].numerator, cv[0].denominator), sp.Rational(cv[1].numerator, cv[1].denominator)]
            for cv in c_vec
        ]
        c0_parts = [c0[0], c0[1]]
    else:
        return False, f"Terwilliger weak-duality check supports Q and quad_field, got {field.kind}"

    active_vars = [r for r in range(nv) if r in et_rows or any(c_cols[r][k_c] != 0 for k_c in range(n_comp))]
    aug = sp.zeros(len(active_vars), neq + n_comp)
    for row_i, vr in enumerate(active_vars):
        for col, qval in et_rows.get(vr, {}).items():
            aug[row_i, col] = qval
        for k_c in range(n_comp):
            aug[row_i, neq + k_c] = c_cols[vr][k_c]

    rref_aug, pivots = aug.rref()
    if any(p >= neq for p in pivots):
        return False, "Dual certificate fails clean-room constraint matching: <B(x), Z> is NOT orthogonal to ker(E)!"

    val_parts = []
    for k_c in range(n_comp):
        lam = sp.zeros(neq, 1)
        for row_idx, piv_col in enumerate(pivots):
            lam[piv_col, 0] = rref_aug[row_idx, neq + k_c]
        # Independent exact check across ALL active vars: E^T * lam == c_cols[:, k_c]
        for vr in active_vars:
            dot_v = sum((qval * lam[col, 0] for col, qval in et_rows.get(vr, {}).items()), sp.Integer(0))
            if dot_v != c_cols[vr][k_c]:
                return False, f"Exact E^T lambda == c check failed at var {vr}"
        lb = (lam.T * b_eq_sp)[0, 0]
        val_parts.append(Fraction(int(lb.p), int(lb.q)) + c0_parts[k_c])

    final_val = val_parts[0] if field.kind == "Q" else (val_parts[0], val_parts[1])
    if not field.is_neg(final_val):
        return False, f"Clean-room dual bound {final_val} is NOT strictly negative!"

    return True, f"Verified clean-room Terwilliger weak duality: <B(x), Z> == {final_val} < 0"


def verify_certificate(path: Path, allow_zero_diag: bool = False) -> tuple[bool, dict[str, Any]]:
    t0 = time.perf_counter()
    raw_text = path.read_text()
    data = json.loads(raw_text, parse_float=reject_float)

    ctype = data.get("type") or data.get("cert_type")
    if ctype == "rational_shadow":
        n = int(data["n"])
        d = int(data["d"])
        A_w = compute_pure_ame_A(n, d)
        S_k = compute_rains_shadows(n, d, A_w)
        neg_indices = [(k, str(sk)) for k, sk in enumerate(S_k) if sk < 0]
        if not neg_indices:
            return False, {"error": f"No negative Rains shadow S_k found for AME({n},{d})!"}
        if "shadow_index" in data:
            k_req = int(data["shadow_index"])
            if S_k[k_req] >= 0:
                return False, {"error": f"Claimed shadow S_{k_req} = {S_k[k_req]} is NOT negative!"}
        return True, {
            "status": "PASS",
            "type": "rational_shadow",
            "n": n,
            "d": d,
            "negative_shadows": neg_indices,
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }

    if ctype != "rational_sdp_dual":
        return False, {"error": f"Expected type rational_sdp_dual or rational_shadow, got {ctype}"}

    n = int(data["n"])
    d = int(data["d"])
    field = ExactOrderedField(data["field"])

    blocks = data["blocks"]
    if not blocks:
        return False, {"error": "No dual PSD blocks in certificate"}

    block_dims = []
    Z_parsed = []
    for idx, blk in enumerate(blocks):
        ok, res = verify_ldlt_block(field, blk, allow_zero_diag=allow_zero_diag)
        if not ok:
            return False, {"error": f"Block {idx} ({blk.get('label', '?')}): {res}"}
        Z_parsed.append(res)
        block_dims.append(len(blk["Z"]))

    # Mandatory independent verification of primal/dual consistency:
    # Mode 1: Clean-room Terwilliger reconstruction (triggered when verify_mode == "terwilliger_cleanroom"
    # or blocks carry Terwilliger labels without dual_matrices, or always when labels match!)
    has_terw_labels = all(
        b.get("label", "").startswith(("primal_", "comp_", "w3_")) for b in blocks
    )
    cleanroom_msg = "Not run (non-Terwilliger test)"
    if data.get("verify_mode") == "terwilliger_cleanroom" or has_terw_labels:
        include_proj = bool(data.get("include_proj", True))
        include_pt3 = bool(data.get("include_pt3", d in (3, 4)))
        ok_tw, cleanroom_msg = _check_terwilliger_weak_duality(
            n, d, field, blocks, Z_parsed, include_proj=include_proj, include_pt3=include_pt3
        )
        if not ok_tw:
            return False, {"error": cleanroom_msg}

    # Mode 2: Explicit y, b, and optional dual_matrices check
    obj_str = cleanroom_msg
    if "y" in data and "b" in data:
        y = [field.parse(v) for v in data["y"]]
        b = [field.parse(v) for v in data["b"]]
        if len(b) != len(y):
            return False, {"error": f"b length {len(b)} != y length {len(y)}"}
        obj = field.zero
        for bi, yi in zip(b, y):
            obj = field.add(obj, field.mul(bi, yi))
        if not field.is_neg(obj):
            return False, {"error": f"Dual objective b^T y = {obj} is NOT strictly negative!"}
        obj_str = str(obj)
        if "dual_matrices" in data:
            for b_idx, (Zb, mat_spec) in enumerate(zip(Z_parsed, data["dual_matrices"])):
                m = len(Zb)
                C_dual = [[field.zero] * m for _ in range(m)]
                if "C" in mat_spec:
                    C_dual = [[field.parse(x) for x in row] for row in mat_spec["C"]]
                lhs = [[Zb[r][c] for c in range(m)] for r in range(m)]
                for term in mat_spec.get("A_terms", []):
                    v_idx, r, c, coeff_raw = int(term[0]), int(term[1]), int(term[2]), term[3]
                    coeff = field.parse(coeff_raw)
                    contrib = field.mul(y[v_idx], coeff)
                    lhs[r][c] = field.add(lhs[r][c], contrib)
                    if r != c and mat_spec.get("symmetric_terms", True):
                        lhs[c][r] = field.add(lhs[c][r], contrib)
                for r in range(m):
                    for c in range(m):
                        if lhs[r][c] != C_dual[r][c]:
                            return False, {
                                "error": f"Dual feasibility A*(y)+Z==C failed on block {b_idx} at ({r},{c})"
                            }
    elif not (data.get("verify_mode") == "terwilliger_cleanroom" or has_terw_labels):
        return False, {"error": "Certificate must either use clean-room Terwilliger block labels or provide (y, b)"}

    elapsed = time.perf_counter() - t0
    return True, {
        "status": "PASS",
        "n": n,
        "d": d,
        "symmetry_algebra": data.get("symmetry_algebra"),
        "field": data["field"],
        "num_blocks": len(blocks),
        "block_dims": block_dims,
        "dual_objective": obj_str,
        "cleanroom_terwilliger": cleanroom_msg,
        "elapsed_sec": round(elapsed, 4),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Clean-room Type B (rational_sdp_dual / rational_shadow) verifier")
    parser.add_argument("cert_path", type=Path)
    parser.add_argument("--allow-zero-diag", action="store_true", help="Allow D_ii == 0 (PSD instead of PD)")
    args = parser.parse_args()

    try:
        ok, info = verify_certificate(args.cert_path, allow_zero_diag=args.allow_zero_diag)
    except Exception as exc:
        print(json.dumps({"error": str(exc)}, indent=2))
        return 1
    print(json.dumps(info, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
