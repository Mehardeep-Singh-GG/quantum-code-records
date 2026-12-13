#!/usr/bin/env python3
"""
Standalone Lean 4.16.0 Audit Generator for AME Promoted Certificates (`lean/scripts/gen_audit_lean.py`).

Scans `certificates/*.json` (without trusting floating-point numbers) and emits:
  - `lean/AmeRecord/Certificates/<SafeModName>.lean` per promoted certificate
  - `lean/AmeRecord/Audit.lean` importing all generated certificate modules

Supported certificate types (Track 1 <-> Track 2 parity):
  1. `hsd_mds_fq2`            -> `AmeRecord.HsdMds.certify_hsd_mds_ame_pair`
  2. `additive_fq_graph`      -> `AmeRecord.HsdMds.checkF2LeftInv_sound` across all balanced cuts
  3. `rational_sdp_dual`
       - Mode 1 (`terwilliger_cleanroom` / `primal_` / `comp_` / `w3_`): `checkTerwilligerDualRat_infeasible`
       - Mode 2 (explicit `y`, `b`, `dual_matrices` over `Q` or `Q(sqrt(m))`): `checkConicDualRat_infeasible` / `checkConicDualQuad_infeasible`
  4. `rational_shadow`        -> `checkLinearShadowRat_infeasible`
  5. `mixed_phase_kitamura`   -> `checkMixedPhaseCert_sound`
  6. `exact_algebraic_tensor` -> `checkExactTensorNf_sound` / `checkExactTensorComplexNf_sound`

Zero floats, zero `sorry`, zero `native_decide`, zero custom axioms: every emitted theorem
uses pure `by kernel_rfl` + verified soundness/infeasibility theorems in `AmeRecord`.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import re
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parents[2]
VERIFY_DIR = REPO_ROOT / "compute" / "verify"


def reject_float(lit: str) -> Any:
    raise ValueError(f"Floating-point literal '{lit}' is strictly forbidden in exact certificates")


def parse_frac(val: Any) -> Fraction:
    """Parse an exact integer or rational string ('p/q') into `Fraction`, rejecting decimals/floats."""
    if isinstance(val, bool):
        raise ValueError(f"Boolean {val!r} is not a rational number")
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        s = val.strip()
        if "." in s or "e" in s.lower():
            raise ValueError(f"Decimal/scientific notation '{s}' is forbidden; expected int or 'p/q'")
        return Fraction(s)
    raise ValueError(f"Expected int or rational string, got {type(val).__name__}: {val!r}")


def format_raw_rat(q: Fraction) -> str:
    """Emit a Lean `RawRat` literal directly via `RawRat.zero`, `RawRat.one`, or `RawRat.mk`."""
    if q == 0:
        return "RawRat.zero"
    if q == 1:
        return "RawRat.one"
    dp = q.denominator - 1
    if q.numerator < 0:
        return f"(RawRat.mk ({q.numerator}) {dp})"
    return f"(RawRat.mk {q.numerator} {dp})"


def _balanced_list_append(names: list[str]) -> str:
    if not names:
        return "[]"
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"({_balanced_list_append(names[:mid])} ++ {_balanced_list_append(names[mid:])})"


def emit_chunked_list_def(
    var_name: str,
    elem_type: str,
    items: list[str],
    per_line: int = 6,
    chunk_size: int = 64,
) -> str:
    """Emit a Lean `private def` for a list, chunking long lists to avoid elaboration heartbeat limits."""
    if len(items) <= chunk_size:
        return (
            f"private def {var_name} : List {elem_type} :=\n"
            f"  {format_lean_list(items, indent=2, per_line=per_line)}"
        )
    parts: list[str] = []
    chunk_names: list[str] = []
    for ci, start in enumerate(range(0, len(items), chunk_size)):
        cname = f"{var_name}_c{ci}"
        chunk_names.append(cname)
        chunk_body = format_lean_list(items[start : start + chunk_size], indent=2, per_line=per_line)
        parts.append(f"private def {cname} : List {elem_type} :=\n  {chunk_body}")
    parts.append(f"private def {var_name} : List {elem_type} :=\n  {_balanced_list_append(chunk_names)}")
    return "\n\n".join(parts)


def format_raw_quad(re_q: Fraction, im_q: Fraction) -> str:
    """Emit a Lean `RawQuad` literal using helper `qOf` / `RawQuad.zero`."""
    if re_q == 0 and im_q == 0:
        return "RawQuad.zero"
    return f"(qOf {format_raw_rat(re_q)} {format_raw_rat(im_q)})"


def format_lean_list(items: list[str], indent: int = 2, per_line: int = 8) -> str:
    if not items:
        return "[]"
    pad = " " * indent
    if len(items) <= per_line and all(len(x) <= 24 for x in items):
        return "[" + ", ".join(items) + "]"
    lines = []
    for i in range(0, len(items), per_line):
        chunk = ", ".join(items[i : i + per_line])
        lines.append(chunk)
    joined = (f"\n{pad}, ").join(lines)
    return f"[ {joined} ]"


def sanitize_mod_name(stem: str, used: set[str]) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", stem)
    parts = [p for p in cleaned.split("_") if p]
    if not parts:
        base = "CertUnnamed"
    else:
        base = "Cert_" + "_".join(parts)
    cand = base
    idx = 2
    while cand in used:
        cand = f"{base}_{idx}"
        idx += 1
    used.add(cand)
    return cand


# ============================================================================
# 1. Type A1: `hsd_mds_fq2`
# ============================================================================

def _fp_poly_add(a: list[int], b: list[int], p: int) -> list[int]:
    return [(x + y) % p for x, y in zip(a, b)]


def _fp_poly_mul(a: list[int], b: list[int], mod_low: list[int], p: int) -> list[int]:
    d = len(mod_low)
    prod = [0] * (2 * d)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                prod[i + j] = (prod[i + j] + ai * bj) % p
    for k in range(2 * d - 1, d - 1, -1):
        ck = prod[k] % p
        if ck:
            for i in range(d):
                prod[k - d + i] = (prod[k - d + i] - ck * mod_low[i]) % p
        prod[k] = 0
    return [x % p for x in prod[:d]]


def _fp_poly_pow(a: list[int], exp: int, mod_low: list[int], p: int) -> list[int]:
    d = len(mod_low)
    res = [1] + [0] * (d - 1)
    base = [x % p for x in a]
    e = exp
    while e > 0:
        if e & 1:
            res = _fp_poly_mul(res, base, mod_low, p)
        base = _fp_poly_mul(base, base, mod_low, p)
        e >>= 1
    return res


def _prime_factors(n: int) -> list[int]:
    factors: list[int] = []
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            factors.append(d)
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        factors.append(rem)
    return factors


def _find_prim_gen(p: int, deg: int, mod_low: list[int]) -> list[int]:
    m = (p ** deg) - 1
    one = [1] + [0] * (deg - 1)
    zero = [0] * deg
    req_exps = [m // pf for pf in _prime_factors(m)]
    # Try simple low-degree generators first (t, 1+t, etc.)
    candidates: list[list[int]] = []
    if deg >= 2:
        t = [0, 1] + [0] * (deg - 2)
        candidates.append(t)
        for c0 in range(1, p):
            candidates.append([c0, 1] + [0] * (deg - 2))
    for tup in itertools.product(range(p), repeat=deg):
        cand = list(tup)
        if cand != zero and cand not in candidates:
            candidates.append(cand)
    for g in candidates:
        if _fp_poly_pow(g, m, mod_low, p) != one:
            continue
        if all(_fp_poly_pow(g, r, mod_low, p) != one for r in req_exps):
            return g
    raise ValueError(f"Failed to find primitive generator in F_{p}^{deg}")


def generate_hsd_mds_fq2(mod_name: str, data: dict[str, Any]) -> str:
    n = int(data["n"])
    d = int(data["d"])
    p = int(data["p"])
    e = int(data["e"])
    k = int(data.get("k", n // 2))
    q = int(data.get("q", p ** e))
    if p ** e != q or d != q or n != 2 * k or k < 1:
        raise ValueError(f"Invalid hsd_mds_fq2 parameters: n={n}, d={d}, p={p}, e={e}, k={k}, q={q}")

    m = q * q - 1
    if m > 128:
        raise ValueError(f"Fq2 ZechTab16 supports q^2 - 1 <= 128 (q <= 11); got q={q}, m={m}")

    deg = 2 * e
    poly_raw = data.get("irreducible_poly") or data.get("irreducible_poly_coeffs_low_to_high")
    if poly_raw is None:
        raise ValueError("Missing irreducible_poly / irreducible_poly_coeffs_low_to_high")
    poly_ints = [int(c) % p for c in poly_raw]
    if len(poly_ints) != deg + 1 or poly_ints[-1] == 0:
        raise ValueError(f"Expected degree-{deg} polynomial (length {deg + 1}), got length {len(poly_ints)}")
    lc_inv = pow(poly_ints[-1], p - 2, p)
    mod_low = [(c * lc_inv) % p for c in poly_ints[:deg]]

    A_raw = data.get("A") if "A" in data else data.get("matrix_A_poly_coeffs")
    if A_raw is None or len(A_raw) != k or any(len(row) != k for row in A_raw):
        raise ValueError(f"Expected {k}x{k} matrix A in hsd_mds_fq2")

    prim_gen = _find_prim_gen(p, deg, mod_low)
    one = [1] + [0] * (deg - 1)
    zero = [0] * deg

    elem_to_idx: dict[tuple[int, ...], int] = {}
    pow_tab: list[list[int]] = []
    cur = one[:]
    for idx in range(m):
        elem_to_idx[tuple(cur)] = idx
        pow_tab.append(cur)
        cur = _fp_poly_mul(cur, prim_gen, mod_low, p)
    if len(elem_to_idx) != m:
        raise ValueError("Primitive generator did not enumerate full multiplicative group")

    # Zech digits: z[idx] = 0 if 1 + g^idx == 0 else exp + 1
    zech_digits: list[int] = []
    for idx in range(m):
        s_poly = _fp_poly_add(one, pow_tab[idx], p)
        if s_poly == zero:
            zech_digits.append(0)
        else:
            zech_digits.append(elem_to_idx[tuple(s_poly)] + 1)

    words: list[int] = []
    for blk in range(16):
        w = 0
        for off in range(8):
            pos = 8 * blk + off
            digit = zech_digits[pos] if pos < m else 0
            w += digit * (130 ** off)
        words.append(w)

    # Encode matrix A as integers in 0..m
    A_encoded: list[list[str]] = []
    for r in range(k):
        row_enc: list[str] = []
        for c in range(k):
            entry = A_raw[r][c]
            if isinstance(entry, int):
                poly_e = [entry % p] + [0] * (deg - 1)
            else:
                poly_e = [int(x) % p for x in entry] + [0] * (deg - len(entry))
                poly_e = poly_e[:deg]
            val = 0 if poly_e == zero else elem_to_idx[tuple(poly_e)] + 1
            row_enc.append(str(val))
        A_encoded.append(row_enc)

    char_two = "true" if p == 2 else "false"
    word_fields = ", ".join(f"w{i} := {words[i]}" for i in range(16))
    rows_lean = [format_lean_list(r, indent=4, per_line=12) for r in A_encoded]
    mat_data_lean = format_lean_list(rows_lean, indent=2, per_line=1)

    return f"""import AmeRecord.KernelRfl
import AmeRecord.FiniteField
import AmeRecord.HsdMds

namespace AmeRecord.Certificates.{mod_name}

open AmeRecord

def zt : ZechTab16 :=
  {{ {word_fields} }}

def fqCert : Fq2Cert :=
  {{ p := {p}
    e := {e}
    q := {q}
    m := {m}
    charTwo := {char_two}
    modLow := [{", ".join(str(x) for x in mod_low)}]
    primGen := [{", ".join(str(x) for x in prim_gen)}]
    zt := zt }}

theorem fqCert_ok : checkFq2Cert fqCert = true := by kernel_rfl

private def matAData : List (List Nat) :=
  {mat_data_lean}

def matA : Mat (Fq2Elem fqCert) {k} {k} := fun i j =>
  ⟨((matAData.getD i.val []).getD j.val 0) % (fqCert.m + 1),
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem matA_hsd : checkHsdBothBool fqCert {k} matA = true := by kernel_rfl

theorem matA_minors :
    checkHalfMinorsTyped fqCert (cert_m_pos fqCert_ok) matA = true := by kernel_rfl

def ame_pair :
    StabilizerAME (buildHermitianField fqCert fqCert_ok) {2 * k} ×
    StabilizerAME (buildHermitianField fqCert fqCert_ok) {2 * k - 1} :=
  certify_hsd_mds_ame_pair fqCert fqCert_ok (k := {k}) (by omega)
    matA matA_hsd matA_minors

end AmeRecord.Certificates.{mod_name}
"""


# ============================================================================
# 2. Type A2: `additive_fq_graph`
# ============================================================================

def _gf2_left_inverse(mat_rows: list[list[int]], ncols: int) -> list[list[int]]:
    """
    Given a `nrows x ncols` binary matrix G_{T, A} (nrows >= ncols) of full column rank `ncols` over F_2,
    return a `ncols x nrows` binary matrix M such that M * G_{T, A} == I_{ncols} (mod 2).
    """
    nrows = len(mat_rows)
    aug = [mat_rows[r][:] + [1 if c == r else 0 for c in range(nrows)] for r in range(nrows)]
    rank = 0
    for col in range(ncols):
        piv = -1
        for r in range(rank, nrows):
            if aug[r][col] == 1:
                piv = r
                break
        if piv == -1:
            raise ValueError(f"Submatrix G_{{T,A}} failed full column rank over F_2 at col {col}")
        if piv != rank:
            aug[rank], aug[piv] = aug[piv], aug[rank]
        for r in range(nrows):
            if r != rank and aug[r][col] == 1:
                row_r = aug[r]
                row_piv = aug[rank]
                for c in range(ncols + nrows):
                    row_r[c] ^= row_piv[c]
        rank += 1
    return [aug[r][ncols:] for r in range(ncols)]


def generate_additive_fq_graph(mod_name: str, data: dict[str, Any]) -> str:
    n = int(data["n"])
    d = int(data["d"])
    if d < 2 or (d & (d - 1)) != 0:
        raise ValueError(f"additive_fq_graph requires d = 2^m >= 2, got d={d}")
    m = d.bit_length() - 1
    Nq = m * n
    k = n // 2
    rLen = m * k
    tLen = m * (n - k)

    Gamma_raw = data["Gamma"]
    if len(Gamma_raw) != Nq or any(len(row) != Nq for row in Gamma_raw):
        raise ValueError(f"Expected {Nq}x{Nq} Gamma matrix, got {len(Gamma_raw)}")
    G = [[int(x) & 1 for x in row] for row in Gamma_raw]

    cuts_lean: list[str] = []
    for A in itertools.combinations(range(n), k):
        A_set = set(A)
        T = [p for p in range(n) if p not in A_set]
        a_qubits = [p * m + b for p in A for b in range(m)]
        t_qubits = [p * m + b for p in T for b in range(m)]
        submat = [[G[tq][aq] for aq in a_qubits] for tq in t_qubits]
        M = _gf2_left_inverse(submat, rLen)
        a_str = "[" + ", ".join(str(p) for p in A) + "]"
        m_rows_str = format_lean_list(
            ["[" + ", ".join("true" if v else "false" for v in row) + "]" for row in M],
            indent=6,
            per_line=4,
        )
        cuts_lean.append(f"({a_str}, {m_rows_str})")

    g_rows_str = format_lean_list(
        ["[" + ", ".join("true" if v else "false" for v in row) + "]" for row in G],
        indent=2,
        per_line=4,
    )
    cuts_list_str = format_lean_list(cuts_lean, indent=2, per_line=1)

    return f"""import AmeRecord.KernelRfl
import AmeRecord.FiniteField
import AmeRecord.HsdMds

namespace AmeRecord.Certificates.{mod_name}

open AmeRecord

private def graphData : List (List Bool) :=
  {g_rows_str}

def graphG : Mat Bool {Nq} {Nq} := fun i j =>
  (graphData.getD i.val []).getD j.val false

private def chooseSubsets : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (chooseSubsets xs k).map (fun s => x :: s) ++ chooseSubsets xs (k + 1)

private def flatMapQubits (xs : List Nat) (m : Nat) : List Nat :=
  xs.foldr (fun p acc => (List.range m).map (fun b => p * m + b) ++ acc) []

def cutsData : List (List Nat × List (List Bool)) :=
  {cuts_list_str}

private def checkCutEntry (entry : List Nat × List (List Bool)) : Bool :=
  let tParties := (List.range {n}).filter (fun p => !(entry.1.contains p))
  let tQList := flatMapQubits tParties {m}
  let aQList := flatMapQubits entry.1 {m}
  let tQ : Fin {tLen} → Fin {Nq} := fun i => ⟨(tQList.getD i.val 0) % {Nq}, Nat.mod_lt _ (by omega)⟩
  let aQ : Fin {rLen} → Fin {Nq} := fun i => ⟨(aQList.getD i.val 0) % {Nq}, Nat.mod_lt _ (by omega)⟩
  let M : Mat Bool {rLen} {tLen} := fun i j => (entry.2.getD i.val []).getD j.val false
  checkF2LeftInv graphG tQ aQ M

theorem graphG_sym : checkBinaryGraphSym {Nq} graphG = true := by kernel_rfl

theorem cuts_cover_all_balanced :
    (cutsData.map Prod.fst == chooseSubsets (List.range {n}) {k}) = true := by kernel_rfl

theorem cuts_left_inv_ok : allListBool cutsData checkCutEntry = true := by kernel_rfl

theorem balanced_cuts_sound :
    ∀ entry ∈ cutsData,
      let tParties := (List.range {n}).filter (fun p => !(entry.1.contains p))
      let tQ : Fin {tLen} → Fin {Nq} := fun i =>
        ⟨((flatMapQubits tParties {m}).getD i.val 0) % {Nq}, Nat.mod_lt _ (by omega)⟩
      let aQ : Fin {rLen} → Fin {Nq} := fun i =>
        ⟨((flatMapQubits entry.1 {m}).getD i.val 0) % {Nq}, Nat.mod_lt _ (by omega)⟩
      let M : Mat Bool {rLen} {tLen} := fun i j => (entry.2.getD i.val []).getD j.val false
      matMul f2RingSpec M (fun t j => graphG (tQ t) (aQ j)) = matId f2RingSpec {rLen} ∧
      (∀ x : Vec Bool {rLen},
        (∀ t : Fin {tLen},
          f2RingSpec.finSum {rLen} (fun j => f2RingSpec.mul (graphG (tQ t) (aQ j)) (x j)) = false) →
        ∀ j : Fin {rLen}, x j = false) := by
  intro entry hMem
  have hOk : checkCutEntry entry = true := allListBool_sound cuts_left_inv_ok entry hMem
  dsimp only [checkCutEntry] at hOk
  exact checkF2LeftInv_sound graphG _ _ _ hOk

end AmeRecord.Certificates.{mod_name}
"""


# ============================================================================
# 3. Type B: `rational_shadow` & `rational_sdp_dual`
# ============================================================================

def _ensure_verify_imports() -> Any:
    if str(VERIFY_DIR) not in sys.path:
        sys.path.insert(0, str(VERIFY_DIR))
    import cleanroom_terwilliger as ct  # type: ignore
    import cleanroom_verify_sdp as cvs  # type: ignore
    return ct, cvs


def _rains_row_coeffs(n: int, D: int, k: int) -> list[Fraction]:
    """Return rational coefficients [c_{k,0}, c_{k,1}, ..., c_{k,n}] (already divided by D^n)."""
    import math
    denom = D ** n
    coeffs: list[Fraction] = []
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
        coeffs.append(Fraction(inner, denom))
    return coeffs


def generate_rational_shadow(mod_name: str, data: dict[str, Any]) -> str:
    import sympy as sp

    ct, _ = _ensure_verify_imports()
    n = int(data["n"])
    d = int(data["d"])
    A_w = ct.compute_pure_ame_A(n, d)
    S_k = ct.compute_rains_shadows(n, d, A_w)

    if "shadow_index" in data:
        k_req = int(data["shadow_index"])
        if S_k[k_req] >= 0:
            raise ValueError(f"Claimed shadow S_{k_req} = {S_k[k_req]} is not negative")
        k_neg = k_req
    else:
        neg_ks = [k for k, sk in enumerate(S_k) if sk < 0]
        if not neg_ks:
            raise ValueError(f"No negative Rains shadow exists for AME({n},{d})")
        k_neg = neg_ks[0]

    delta = n // 2 + 1
    unknowns = list(range(delta, n + 1))
    nVars = len(unknowns)
    nEqs = n + 1
    q = d * d
    dn = d ** n

    E_rows: list[list[Fraction]] = []
    b_eq: list[Fraction] = []
    for j in range(nEqs):
        E_rows.append(
            [Fraction(ct.krawtchouk(n, q, j, w) - (dn if w == j else 0), dn) for w in unknowns]
        )
        b_eq.append(-Fraction(ct.krawtchouk(n, q, j, 0) - (dn if j == 0 else 0), dn))

    r_coeffs = _rains_row_coeffs(n, d, k_neg)
    s0_val = r_coeffs[0]
    S_row = [r_coeffs[w] for w in unknowns]

    # Solve E^T * lam == S_row in exact Q (since E has full column rank nVars)
    Et = sp.Matrix([[sp.Rational(E_rows[r][c].numerator, E_rows[r][c].denominator) for r in range(nEqs)] for c in range(nVars)])
    rhs = sp.Matrix([[sp.Rational(S_row[c].numerator, S_row[c].denominator)] for c in range(nVars)])
    aug = Et.row_join(rhs)
    rref_aug, pivots = aug.rref()
    if any(p >= nEqs for p in pivots):
        raise RuntimeError("Unexpected unsolvable E^T * lam == S_row in rational_shadow")
    lam = [Fraction(0)] * nEqs
    for r_i, piv_c in enumerate(pivots):
        val = rref_aug[r_i, nEqs]
        lam[piv_c] = Fraction(int(val.p), int(val.q))

    # Sanity check in Python before emitting
    lhs_check = sum(lam[r] * b_eq[r] for r in range(nEqs)) + s0_val
    if lhs_check != S_k[k_neg] or lhs_check >= 0:
        raise RuntimeError(f"Shadow Farkas check mismatch: {lhs_check} vs {S_k[k_neg]}")

    E_lean = format_lean_list(
        [format_lean_list([format_raw_rat(v) for v in row], indent=4, per_line=6) for row in E_rows],
        indent=2,
        per_line=1,
    )
    bEq_lean = format_lean_list([format_raw_rat(v) for v in b_eq], indent=2, per_line=6)
    S_lean = format_lean_list([format_raw_rat(v) for v in S_row], indent=2, per_line=6)
    lam_lean = format_lean_list([format_raw_rat(v) for v in lam], indent=2, per_line=6)

    return f"""import AmeRecord.KernelRfl
import AmeRecord.RationalSdp

namespace AmeRecord.Certificates.{mod_name}

open AmeRecord

private def rOf (n : Int) (d : Nat := 1) : RawRat := ⟨n, d - 1⟩

private def EData : List (List RawRat) :=
  {E_lean}

private def bEqData : List RawRat :=
  {bEq_lean}

private def SRowData : List RawRat :=
  {S_lean}

private def lamData : List RawRat :=
  {lam_lean}

def matE : Mat RawRat {nEqs} {nVars} := fun i j =>
  (EData.getD i.val []).getD j.val RawRat.zero

def vecBEq : Vec RawRat {nEqs} := fun i => bEqData.getD i.val RawRat.zero

def matS : Mat RawRat 1 {nVars} := fun _ j => SRowData.getD j.val RawRat.zero

def vecS0 : Vec RawRat 1 := fun _ => {format_raw_rat(s0_val)}

def vecLam : Vec RawRat {nEqs} := fun i => lamData.getD i.val RawRat.zero

def vecU : Vec RawRat 1 := fun _ => RawRat.one

def vecZ : Vec RawRat {nVars} := fun _ => RawRat.zero

theorem shadow_ok :
    checkLinearShadowRat {nVars} {nEqs} 1 matE vecBEq matS vecS0 vecLam vecU vecZ = true := by
  kernel_rfl

theorem shadow_infeasible {{F : Type}} (OF : OrderedFieldSpec F)
    (hPrimal : IsLinearShadowPrimal OF (evalMatQ OF matE) (evalVecQ OF vecBEq)
      (evalMatQ OF matS) (evalVecQ OF vecS0)) : False :=
  checkLinearShadowRat_infeasible OF shadow_ok hPrimal

end AmeRecord.Certificates.{mod_name}
"""


def _parse_quad_elem(field: Any, raw: Any) -> tuple[Fraction, Fraction]:
    if field.kind == "Q":
        return (field.parse(raw), Fraction(0))
    val = field.parse(raw)
    return (val[0], val[1])


def _emit_fin_zero_guard(dim_expr: str, body: str) -> str:
    return body


def generate_conic_dual(mod_name: str, data: dict[str, Any]) -> str:
    _, cvs = _ensure_verify_imports()
    field = cvs.ExactOrderedField(data["field"])
    if field.kind not in ("Q", "quad_field"):
        raise ValueError(f"Lean RationalSdp supports Q and quad_field, got {field.kind}")

    y_raw = data["y"]
    b_raw = data["b"]
    blocks = data["blocks"]
    dual_mats = data.get("dual_matrices")
    if dual_mats is None or len(dual_mats) != len(blocks):
        raise ValueError("Explicit conic certificate requires dual_matrices matching blocks")

    nVars = len(y_raw)
    nBlocks = len(blocks)
    dims = [len(blk["Z"]) for blk in blocks]

    is_quad = field.kind == "quad_field"
    rad = field.m
    el_type = "RawQuad" if is_quad else "RawRat"

    def fmt_elem(raw: Any) -> str:
        re_q, im_q = _parse_quad_elem(field, raw)
        return format_raw_quad(re_q, im_q) if is_quad else format_raw_rat(re_q)

    def fmt_parsed_elem(val: Any) -> str:
        if is_quad:
            return format_raw_quad(val[0], val[1])
        return format_raw_rat(val)

    y_items = [fmt_elem(v) for v in y_raw]
    b_items = [fmt_elem(v) for v in b_raw]
    vecB_def = emit_chunked_list_def("vecBData", el_type, b_items, per_line=6)
    vecY_def = emit_chunked_list_def("vecYData", el_type, y_items, per_line=6)

    Z_blocks_lean: list[str] = []
    L_blocks_lean: list[str] = []
    D_blocks_lean: list[str] = []
    C_blocks_lean: list[str] = []
    blk_tree_defs: list[str] = []
    blk_tree_names: list[str] = []

    for bi, (blk, mspec) in enumerate(zip(blocks, dual_mats)):
        dim = dims[bi]
        Z_blocks_lean.append(
            format_lean_list(
                [format_lean_list([fmt_elem(x) for x in row], indent=6, per_line=6) for row in blk["Z"]],
                indent=4,
                per_line=1,
            )
        )
        L_blocks_lean.append(
            format_lean_list(
                [format_lean_list([fmt_elem(x) for x in row], indent=6, per_line=6) for row in blk["L"]],
                indent=4,
                per_line=1,
            )
        )
        D_blocks_lean.append(format_lean_list([fmt_elem(x) for x in blk["D"]], indent=4, per_line=6))

        if "C" in mspec:
            C_rows = mspec["C"]
            C_blocks_lean.append(
                format_lean_list(
                    [format_lean_list([fmt_elem(x) for x in row], indent=6, per_line=6) for row in C_rows],
                    indent=4,
                    per_line=1,
                )
            )
        else:
            C_blocks_lean.append("[]")

        # Build sparse nonzero (vi, r, c, coeff) terms for block bi
        sym_terms = bool(mspec.get("symmetric_terms", True))
        merged: dict[tuple[int, int, int], Any] = {}
        for term in mspec.get("A_terms", []):
            vi, r, c, coeff_raw = int(term[0]), int(term[1]), int(term[2]), term[3]
            coeff = field.parse(coeff_raw)
            k1 = (vi, r, c)
            cur1 = merged.get(k1, field.zero)
            merged[k1] = field.add(cur1, coeff)
            if r != c and sym_terms:
                k2 = (vi, c, r)
                cur2 = merged.get(k2, field.zero)
                merged[k2] = field.add(cur2, coeff)

        sparse_items: list[str] = []
        for (vi, r, c), val in sorted(merged.items()):
            is_nz = (val != (Fraction(0), Fraction(0))) if is_quad else (val != 0)
            if is_nz:
                sparse_items.append(f"({vi}, {r}, {c}, {fmt_parsed_elem(val)})")
        tname = f"bTerms_{bi}"
        blk_tree_names.append(tname)
        blk_tree_defs.append(
            emit_chunked_list_def(tname, f"(Nat × Nat × Nat × {el_type})", sparse_items, per_line=4)
        )

    b_dims_lean = format_lean_list([str(d) for d in dims], indent=2, per_line=16)
    trees_block = "\n\n".join(blk_tree_defs)
    trees_list = format_lean_list(blk_tree_names, indent=2, per_line=8)

    zero_lit = "RawQuad.zero" if is_quad else "RawRat.zero"
    q_helper = "\nprivate def qOf (re im : RawRat) : RawQuad := ⟨re, im⟩\n" if is_quad else ""
    sparse_mat_fn = "sparseMatQuad" if is_quad else "sparseMatRat"

    if nBlocks == 0:
        raise ValueError("Certificate has 0 blocks")

    if is_quad:
        check_thm = (
            f"checkConicDualQuadSparse {rad} {nVars} {nBlocks} bDim vecB matC bTerms vecY matZ matL vecD = true"
        )
        infeas_thm = f"""theorem conic_infeasible {{F : Type}} (OF : OrderedFieldSpec F)
    {{rho : F}} (hrho_nn : OF.nonneg rho) (hrho_sq : OF.mul rho rho = OF.ofNat {rad})
    (hPrimal : IsConicPrimal OF (evalVecQuad OF rho vecB)
      (fun b => evalMatQuad OF rho (matC b))
      (fun b v => evalMatQuad OF rho (matA b v))) : False :=
  checkConicDualQuadSparse_infeasible OF (rad := {rad}) (by omega) hrho_nn hrho_sq conic_ok hPrimal"""
    else:
        check_thm = (
            f"checkConicDualRatSparse {nVars} {nBlocks} bDim vecB matC bTerms vecY matZ matL vecD = true"
        )
        infeas_thm = """theorem conic_infeasible {F : Type} (OF : OrderedFieldSpec F)
    (hPrimal : IsConicPrimal OF (evalVecQ OF vecB)
      (fun b => evalMatQ OF (matC b))
      (fun b v => evalMatQ OF (matA b v))) : False :=
  checkConicDualRatSparse_infeasible OF conic_ok hPrimal"""

    return f"""import AmeRecord.KernelRfl
import AmeRecord.RationalSdp

namespace AmeRecord.Certificates.{mod_name}

open AmeRecord

private def rOf (n : Int) (d : Nat := 1) : RawRat := ⟨n, d - 1⟩
{q_helper}
private def bDimData : List Nat :=
  {b_dims_lean}

def bDim (b : Fin {nBlocks}) : Nat := bDimData.getD b.val 1

{vecB_def}

{vecY_def}

private def matZData : List (List (List {el_type})) :=
  {format_lean_list(Z_blocks_lean, indent=2, per_line=1)}

private def matLData : List (List (List {el_type})) :=
  {format_lean_list(L_blocks_lean, indent=2, per_line=1)}

private def vecDData : List (List {el_type}) :=
  {format_lean_list(D_blocks_lean, indent=2, per_line=1)}

private def matCData : List (List (List {el_type})) :=
  {format_lean_list(C_blocks_lean, indent=2, per_line=1)}

{trees_block}

private def bTermsData : List (List (Nat × Nat × Nat × {el_type})) :=
  {trees_list}

def vecB : Vec {el_type} {nVars} := fun i => vecBData.getD i.val {zero_lit}

def vecY : Vec {el_type} {nVars} := fun i => vecYData.getD i.val {zero_lit}

def matZ (b : Fin {nBlocks}) : Mat {el_type} (bDim b) (bDim b) :=
  let rows := matZData.getD b.val []
  fun i j => (rows.getD i.val []).getD j.val {zero_lit}

def matL (b : Fin {nBlocks}) : Mat {el_type} (bDim b) (bDim b) :=
  let rows := matLData.getD b.val []
  fun i j => (rows.getD i.val []).getD j.val {zero_lit}

def vecD (b : Fin {nBlocks}) : Vec {el_type} (bDim b) :=
  let row := vecDData.getD b.val []
  fun i => row.getD i.val {zero_lit}

def matC (b : Fin {nBlocks}) : Mat {el_type} (bDim b) (bDim b) :=
  let rows := matCData.getD b.val []
  fun i j => (rows.getD i.val []).getD j.val {zero_lit}

def bTerms (b : Fin {nBlocks}) : List (Nat × Nat × Nat × {el_type}) :=
  bTermsData.getD b.val []

def matA (b : Fin {nBlocks}) (v : Fin {nVars}) : Mat {el_type} (bDim b) (bDim b) :=
  {sparse_mat_fn} {nVars} (bDim b) (bTerms b) v

theorem conic_ok :
    {check_thm} := by
  kernel_rfl

{infeas_thm}

end AmeRecord.Certificates.{mod_name}
"""


def generate_terwilliger_dual(mod_name: str, data: dict[str, Any]) -> str:
    import sympy as sp

    ct, cvs = _ensure_verify_imports()
    field = cvs.ExactOrderedField(data["field"])
    if field.kind != "Q":
        raise ValueError(
            f"Terwilliger Lean dual currently supports field='Q' (got '{field.kind}'); "
            "add checkTerwilligerDualQuad if Q(sqrt(m)) Terwilliger certificates are promoted."
        )

    n = int(data["n"])
    d = int(data["d"])
    blocks = data["blocks"]
    nBlocks = len(blocks)
    dims = [len(blk["Z"]) for blk in blocks]
    include_proj = bool(data.get("include_proj", True))
    include_pt3 = bool(data.get("include_pt3", d in (3, 4)))
    need_l15 = any(b.get("label", "").startswith(("primal_", "comp_")) for b in blocks)

    if d == 2:
        sys_data = ct.build_system_d2(n, include_proj=include_proj)
    elif d == 4:
        sys_data = ct.build_system_d4(n, include_proj=include_proj, include_pt3=include_pt3)
    elif d == 3:
        sys_data = ct.build_system_d3(n, include_proj=include_proj, include_pt3=include_pt3, build_blocks=need_l15)
    else:
        raise ValueError(f"Unsupported d={d} for clean-room Terwilliger reconstruction")

    label_map = {blk["label"]: blk for blk in sys_data["blocks"]}
    nv = len(sys_data["free_keys"])
    eq_rows = sys_data["eq_rows"]
    neq = len(eq_rows)

    Z_parsed = [[[field.parse(x) for x in row] for row in blk["Z"]] for blk in blocks]
    L_parsed = [[[field.parse(x) for x in row] for row in blk["L"]] for blk in blocks]
    D_parsed = [[field.parse(x) for x in blk["D"]] for blk in blocks]

    c0 = Fraction(0)
    c_vec = [Fraction(0)] * nv
    C_blocks_lean: list[str] = []
    f_tree_defs: list[str] = []
    f_tree_names: list[str] = []

    def to_frac(val: Any) -> Fraction:
        if isinstance(val, Fraction):
            return val
        if isinstance(val, int):
            return Fraction(val, 1)
        return field.parse(str(val))

    for bi, (blk_spec, Zb) in enumerate(zip(blocks, Z_parsed)):
        lbl = blk_spec.get("label", "")
        if lbl in label_map:
            primal_blk = label_map[lbl]
        elif lbl.startswith("w3_"):
            m1, ms, mE, k_w = [int(p) for p in lbl.split("_")[1:]]
            if d == 4:
                primal_blk = ct.build_w3_block_d4(n, m1, ms, mE, k_w, sys_data)
            elif d == 3:
                primal_blk = ct.build_w3_block_d3(n, m1, ms, mE, k_w, sys_data)
            else:
                raise ValueError(f"W3 block {lbl} unsupported for d={d}")
        else:
            raise ValueError(f"Unknown Terwilliger block label {lbl!r}")

        dim = primal_blk["dim"]
        if dim != dims[bi]:
            raise ValueError(f"Block {lbl!r} dimension mismatch: {dims[bi]} vs {dim}")

        C_b = primal_blk["const"]
        C_frac = [[to_frac(C_b[r][c]) for c in range(dim)] for r in range(dim)]
        for r in range(dim):
            for c in range(dim):
                if C_frac[r][c] and Zb[r][c]:
                    c0 += C_frac[r][c] * Zb[r][c]

        if all(C_frac[r][c] == 0 for r in range(dim) for c in range(dim)):
            C_blocks_lean.append("[]")
        else:
            C_blocks_lean.append(
                format_lean_list(
                    [format_lean_list([format_raw_rat(x) for x in row], indent=6, per_line=6) for row in C_frac],
                    indent=4,
                    per_line=1,
                )
            )

        sparse_f: list[str] = []
        for vi, entries in sorted(primal_blk["vars"].items()):
            acc = Fraction(0)
            for (r, c), val in sorted(entries.items()):
                fv = to_frac(val)
                if fv != 0:
                    sparse_f.append(f"({vi}, {r}, {c}, {format_raw_rat(fv)})")
                    acc += fv * Zb[r][c]
            c_vec[vi] += acc
        tname = f"fTerms_{bi}"
        f_tree_names.append(tname)
        f_tree_defs.append(
            emit_chunked_list_def(tname, "(Nat × Nat × Nat × RawRat)", sparse_f, per_line=4)
        )

    # Reconstruct exact lambda: E^T * lam == c_vec
    lam = [Fraction(0)] * neq
    if nv > 0 and neq > 0:
        et_rows: dict[int, dict[int, sp.Rational]] = defaultdict(dict)
        for r_i, (r_dict, _) in enumerate(eq_rows):
            for vi, val in r_dict.items():
                if val:
                    et_rows[vi][r_i] = sp.Rational(val.numerator, val.denominator)
        active_vars = [r for r in range(nv) if r in et_rows or c_vec[r] != 0]
        aug = sp.zeros(len(active_vars), neq + 1)
        for row_i, vr in enumerate(active_vars):
            for col, qval in et_rows.get(vr, {}).items():
                aug[row_i, col] = qval
            aug[row_i, neq] = sp.Rational(c_vec[vr].numerator, c_vec[vr].denominator)
        rref_aug, pivots = aug.rref()
        if any(p >= neq for p in pivots):
            raise ValueError("Clean-room Terwilliger constraint matching failed: c not in rowspace(E)")
        for row_idx, piv_col in enumerate(pivots):
            qval = rref_aug[row_idx, neq]
            lam[piv_col] = Fraction(int(qval.p), int(qval.q))

    e_terms: list[str] = []
    b_eq_list = [Fraction(0)] * neq
    for r_i, (r_dict, rhs) in enumerate(eq_rows):
        b_eq_list[r_i] = to_frac(rhs)
        for vi, val in sorted(r_dict.items()):
            fv = to_frac(val)
            if fv != 0:
                e_terms.append(f"({r_i}, {vi}, {format_raw_rat(fv)})")

    eTerms_def = emit_chunked_list_def("eTermsData", "(Nat × Nat × RawRat)", e_terms, per_line=4)
    vecBEq_def = emit_chunked_list_def("vecBEqData", "RawRat", [format_raw_rat(x) for x in b_eq_list], per_line=6)
    vecLam_def = emit_chunked_list_def("vecLamData", "RawRat", [format_raw_rat(x) for x in lam], per_line=6)

    Z_blocks_lean = [
        format_lean_list(
            [format_lean_list([format_raw_rat(x) for x in row], indent=6, per_line=6) for row in Zb],
            indent=4,
            per_line=1,
        )
        for Zb in Z_parsed
    ]
    L_blocks_lean = [
        format_lean_list(
            [format_lean_list([format_raw_rat(x) for x in row], indent=6, per_line=6) for row in Lb],
            indent=4,
            per_line=1,
        )
        for Lb in L_parsed
    ]
    D_blocks_lean = [format_lean_list([format_raw_rat(x) for x in Db], indent=4, per_line=6) for Db in D_parsed]

    b_dims_lean = format_lean_list([str(d) for d in dims], indent=2, per_line=16)
    f_trees_block = "\n\n".join(f_tree_defs)
    f_trees_list = format_lean_list(f_tree_names, indent=2, per_line=8)

    return f"""import AmeRecord.KernelRfl
import AmeRecord.RationalSdp

namespace AmeRecord.Certificates.{mod_name}

open AmeRecord

private def rOf (n : Int) (d : Nat := 1) : RawRat := ⟨n, d - 1⟩

private def bDimData : List Nat :=
  {b_dims_lean}

def bDim (b : Fin {nBlocks}) : Nat := bDimData.getD b.val 1

{eTerms_def}

{vecBEq_def}

{vecLam_def}

private def matCData : List (List (List RawRat)) :=
  {format_lean_list(C_blocks_lean, indent=2, per_line=1)}

{f_trees_block}

private def fTermsData : List (List (Nat × Nat × Nat × RawRat)) :=
  {f_trees_list}

private def matZData : List (List (List RawRat)) :=
  {format_lean_list(Z_blocks_lean, indent=2, per_line=1)}

private def matLData : List (List (List RawRat)) :=
  {format_lean_list(L_blocks_lean, indent=2, per_line=1)}

private def vecDData : List (List RawRat) :=
  {format_lean_list(D_blocks_lean, indent=2, per_line=1)}

def matE : Mat RawRat {neq} {nv} :=
  sparseEqMatRat {neq} {nv} eTermsData

def vecBEq : Vec RawRat {neq} := fun i => vecBEqData.getD i.val RawRat.zero

def vecLam : Vec RawRat {neq} := fun i => vecLamData.getD i.val RawRat.zero

def matC (b : Fin {nBlocks}) : Mat RawRat (bDim b) (bDim b) :=
  let rows := matCData.getD b.val []
  fun i j => (rows.getD i.val []).getD j.val RawRat.zero

def fTerms (b : Fin {nBlocks}) : List (Nat × Nat × Nat × RawRat) :=
  fTermsData.getD b.val []

def matF (b : Fin {nBlocks}) (v : Fin {nv}) : Mat RawRat (bDim b) (bDim b) :=
  sparseMatRat {nv} (bDim b) (fTerms b) v

def matZ (b : Fin {nBlocks}) : Mat RawRat (bDim b) (bDim b) :=
  let rows := matZData.getD b.val []
  fun i j => (rows.getD i.val []).getD j.val RawRat.zero

def matL (b : Fin {nBlocks}) : Mat RawRat (bDim b) (bDim b) :=
  let rows := matLData.getD b.val []
  fun i j => (rows.getD i.val []).getD j.val RawRat.zero

def vecD (b : Fin {nBlocks}) : Vec RawRat (bDim b) :=
  let row := vecDData.getD b.val []
  fun i => row.getD i.val RawRat.zero

theorem terw_ok :
    checkTerwilligerDualRatSparse {nv} {neq} {nBlocks} bDim eTermsData vecBEq matC fTerms vecLam matZ matL vecD = true := by
  kernel_rfl

theorem terw_infeasible {{F : Type}} (OF : OrderedFieldSpec F)
    (hPrimal : IsTerwilligerPrimal OF (evalMatQ OF matE) (evalVecQ OF vecBEq)
      (fun b => evalMatQ OF (matC b)) (fun b v => evalMatQ OF (matF b v))) : False :=
  checkTerwilligerDualRatSparse_infeasible OF terw_ok hPrimal

end AmeRecord.Certificates.{mod_name}
"""


def generate_rational_sdp_dual(mod_name: str, data: dict[str, Any]) -> str:
    blocks = data["blocks"]
    has_terw_labels = bool(blocks) and all(
        b.get("label", "").startswith(("primal_", "comp_", "w3_")) for b in blocks
    )
    if "dual_matrices" in data and data.get("verify_mode") != "terwilliger_cleanroom":
        return generate_conic_dual(mod_name, data)
    if data.get("verify_mode") == "terwilliger_cleanroom" or has_terw_labels:
        return generate_terwilliger_dual(mod_name, data)
    raise ValueError("rational_sdp_dual certificate must either be terwilliger_cleanroom or include dual_matrices")


# ============================================================================
# 4. Type C: `mixed_phase_kitamura`
# ============================================================================

def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def _fq_add_poly(a: list[int], b: list[int], p: int) -> list[int]:
    return [(x + y) % p for x, y in zip(a, b)]


def _fq_mul_poly(a: list[int], b: list[int], mod_low: list[int], p: int) -> list[int]:
    e = len(mod_low)
    prod = [0] * (2 * e)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                prod[i + j] = (prod[i + j] + ai * bj) % p
    for k in range(2 * e - 1, e - 1, -1):
        ck = prod[k] % p
        if ck:
            for i in range(e):
                prod[k - e + i] = (prod[k - e + i] - ck * mod_low[i]) % p
        prod[k] = 0
    return [x % p for x in prod[:e]]


def _fq_norm_elem(raw: Any, p: int, e: int) -> list[int]:
    if isinstance(raw, int):
        if e == 1:
            return [raw % p]
        # Allow base-p integer encoding if 0 <= raw < p^e
        if 0 <= raw < (p ** e):
            out = []
            rem = raw
            for _ in range(e):
                out.append(rem % p)
                rem //= p
            return out
        return [raw % p] + [0] * (e - 1)
    if isinstance(raw, list):
        if len(raw) > e:
            raise ValueError(f"Field element poly length {len(raw)} > e={e}")
        return [int(x) % p for x in raw] + [0] * (e - len(raw))
    raise ValueError(f"Unsupported mixed_phase field element: {raw!r}")


def _encode_poly_base_p(poly: list[int], p: int) -> int:
    acc = 0
    for i, c in enumerate(poly):
        acc += (c % p) * (p ** i)
    return acc


def generate_mixed_phase_kitamura(mod_name: str, data: dict[str, Any]) -> str:
    N = int(data["n"])
    q = int(data["q"])
    if "p" in data and "e" in data:
        p = int(data["p"])
        e = int(data["e"])
    elif _is_prime(q):
        p = q
        e = 1
    else:
        raise ValueError(f"Composite q={q} requires explicit p and e")
    if p ** e != q:
        raise ValueError(f"p^e = {p}^{e} != q={q}")

    G_raw = data["G"]
    H_raw = data["H"]
    B_raw = data["B"]
    C_raw = data["C"]

    G_rows = [[int(v) & 1 for v in row] for row in G_raw]
    H_rows = [[_encode_poly_base_p(_fq_norm_elem(v, p, e), p) for v in row] for row in H_raw]
    B_rows = [[_encode_poly_base_p(_fq_norm_elem(v, p, e), p) for v in row] for row in B_raw]
    C_rows = [[_encode_poly_base_p(_fq_norm_elem(v, p, e), p) for v in row] for row in C_raw]

    g3_raw = data.get("G3") or []
    if len(g3_raw) > 1:
        raise ValueError(
            f"MixedPhase.lean currently supports at most 1 cubic G3 triple, got {len(g3_raw)}"
        )
    if len(g3_raw) == 1:
        a, b, c = sorted(int(x) for x in g3_raw[0])
        g3_lean = f"some (⟨{a}, by omega⟩, ⟨{b}, by omega⟩, ⟨{c}, by omega⟩)"
    else:
        g3_lean = "none"

    if e == 1:
        field_block = f"""theorem fp_ok : checkPrimeFieldInv {p} = true := by kernel_rfl

def mfSpec : MixedFieldSpec {p} {p} := fpMixedFieldSpec {p} fp_ok"""
    else:
        poly_raw = data.get("irreducible_poly")
        if poly_raw is None:
            raise ValueError(f"Extension q={p}^{e} requires irreducible_poly")
        poly_ints = [int(c) % p for c in poly_raw]
        if len(poly_ints) != e + 1 or poly_ints[-1] == 0:
            raise ValueError(f"Expected degree-{e} irreducible_poly, got length {len(poly_ints)}")
        lc_inv = pow(poly_ints[-1], p - 2, p)
        mod_low = [(c * lc_inv) % p for c in poly_ints[:e]]

        # Decode 0..q-1 into base-p polynomials and precompute exact tables
        polys = [[(x // (p ** i)) % p for i in range(e)] for x in range(q)]
        add_tab = [
            [_encode_poly_base_p(_fq_add_poly(polys[x], polys[y], p), p) for y in range(q)]
            for x in range(q)
        ]
        mul_tab = [
            [_encode_poly_base_p(_fq_mul_poly(polys[x], polys[y], mod_low, p), p) for y in range(q)]
            for x in range(q)
        ]
        neg_tab = [_encode_poly_base_p([(p - c) % p for c in polys[x]], p) for x in range(q)]
        inv_tab = [0] * q
        for x in range(1, q):
            for y in range(1, q):
                if mul_tab[x][y] == 1:
                    inv_tab[x] = y
                    break

        # Trace Tr_{F_q / F_p}(x) = sum_{j=0}^{e-1} x^{p^j}
        def fq_pow(x_idx: int, exp: int) -> int:
            res = 1
            base = x_idx
            rem = exp
            while rem > 0:
                if rem & 1:
                    res = mul_tab[res][base]
                base = mul_tab[base][base]
                rem >>= 1
            return res

        tr_tab: list[int] = []
        tr_witness = 0
        for x in range(q):
            acc_poly = [0] * e
            for j in range(e):
                pj_idx = fq_pow(x, p ** j)
                acc_poly = _fq_add_poly(acc_poly, polys[pj_idx], p)
            if any(acc_poly[i] != 0 for i in range(1, e)):
                raise RuntimeError("Trace failed to land in F_p")
            tr_val = acc_poly[0]
            tr_tab.append(tr_val)
            if tr_val == 1 and tr_witness == 0:
                tr_witness = x

        add_str = format_lean_list([format_lean_list([str(v) for v in row], indent=4, per_line=16) for row in add_tab], indent=2, per_line=1)
        mul_str = format_lean_list([format_lean_list([str(v) for v in row], indent=4, per_line=16) for row in mul_tab], indent=2, per_line=1)
        to_poly_str = format_lean_list([format_lean_list([str(c) for c in pl], indent=4, per_line=8) for pl in polys], indent=2, per_line=4)

        field_block = f"""private def addArr : List (List Nat) :=
  {add_str}

private def mulArr : List (List Nat) :=
  {mul_str}

private def negArr : List Nat := [{", ".join(str(v) for v in neg_tab)}]
private def invArr : List Nat := [{", ".join(str(v) for v in inv_tab)}]
private def trArr  : List Nat := [{", ".join(str(v) for v in tr_tab)}]
private def polyArr : List (List Nat) :=
  {to_poly_str}

def fqCert : MixedFqCert :=
  {{ p := {p}
    e := {e}
    q := {q}
    modLow := [{", ".join(str(v) for v in mod_low)}]
    embedTab := fun x => x % {p}
    trTab := fun x => trArr.getD x 0
    addTab := fun x y => (addArr.getD x []).getD y 0
    mulTab := fun x y => (mulArr.getD x []).getD y 0
    negTab := fun x => negArr.getD x 0
    invTab := fun x => invArr.getD x 0
    toPolyTab := fun x => polyArr.getD x []
    trWitness := {tr_witness} }}

theorem fqCert_ok : checkMixedFqCert fqCert = true := by kernel_rfl

def mfSpec : MixedFieldSpec {p} {q} := fqExtMixedFieldSpec fqCert fqCert_ok"""

    def fmt_nat_mat(rows: list[list[int]]) -> str:
        return format_lean_list(
            [format_lean_list([str(v) for v in row], indent=4, per_line=16) for row in rows],
            indent=2,
            per_line=1,
        )

    slice_size = 16
    num_cuts = math.comb(N, N // 2)
    if num_cuts <= 24:
        proof_block = f"""theorem mixed_ok :
    checkMixedPhaseCert mfSpec matG matH matC matB optG3 = true := by kernel_rfl

theorem mixed_sound :
    ∃ (hG : ∀ i j, matG i j = matG j i)
      (hH : ∀ i j, matH i j = matH j i)
      (hC : ∀ i j, matC i j = matC j i),
      IsMixedPhaseAme mfSpec ⟨matG, matH, matC, matB, optG3, hG, hH, hC⟩ :=
  checkMixedPhaseCert_sound mfSpec matG matH matC matB optG3 mixed_ok"""
    else:
        ranges = [(s, min(slice_size, num_cuts - s)) for s in range(0, num_cuts, slice_size)]
        ranges_lit = ", ".join(f"({s}, {c})" for s, c in ranges)
        slice_thms = "\n".join(
            f"theorem mixed_slice_{si} :\n"
            f"    checkMixedPhaseCertSlice mfSpec matG matH matC matB optG3 {s} {c} = true := by kernel_rfl"
            for si, (s, c) in enumerate(ranges)
        )
        rfl_pat = " | ".join("rfl" for _ in ranges)
        exact_branches = "\n".join(f"  · exact mixed_slice_{si}" for si in range(len(ranges)))
        proof_block = f"""theorem mixed_hdr_ok :
    checkMixedPhaseCertHeader mfSpec matG matH matC = true := by kernel_rfl

{slice_thms}

theorem mixed_cov_ok :
    checkSliceRangesCover (combMasks {N} ({N} / 2)).length 0 [{ranges_lit}] = true := by kernel_rfl

theorem mixed_sound :
    ∃ (hG : ∀ i j, matG i j = matG j i)
      (hH : ∀ i j, matH i j = matH j i)
      (hC : ∀ i j, matC i j = matC j i),
      IsMixedPhaseAme mfSpec ⟨matG, matH, matC, matB, optG3, hG, hH, hC⟩ := by
  refine checkMixedPhaseCert_of_slices mfSpec matG matH matC matB optG3
    mixed_hdr_ok [{ranges_lit}] mixed_cov_ok ?_
  rintro sc hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with {rfl_pat}
{exact_branches}"""

    return f"""import AmeRecord.KernelRfl
import AmeRecord.MixedPhase

namespace AmeRecord.Certificates.{mod_name}

open AmeRecord

{field_block}

private def dataG : List (List Nat) :=
  {fmt_nat_mat(G_rows)}

private def dataH : List (List Nat) :=
  {fmt_nat_mat(H_rows)}

private def dataB : List (List Nat) :=
  {fmt_nat_mat(B_rows)}

private def dataC : List (List Nat) :=
  {fmt_nat_mat(C_rows)}

def matG : Mat (Fin 2) {N} {N} := fun i j =>
  ⟨((dataG.getD i.val []).getD j.val 0) % 2, Nat.mod_lt _ (by omega)⟩

def matH : Mat (Fin {q}) {N} {N} := fun i j =>
  ⟨((dataH.getD i.val []).getD j.val 0) % {q}, Nat.mod_lt _ (by omega)⟩

def matB : Mat (Fin {q}) {N} {N} := fun i j =>
  ⟨((dataB.getD i.val []).getD j.val 0) % {q}, Nat.mod_lt _ (by omega)⟩

def matC : Mat (Fin {q}) {N} {N} := fun i j =>
  ⟨((dataC.getD i.val []).getD j.val 0) % {q}, Nat.mod_lt _ (by omega)⟩

def optG3 : Option (Fin {N} × Fin {N} × Fin {N}) := {g3_lean}

{proof_block}

end AmeRecord.Certificates.{mod_name}
"""


# ============================================================================
# 5. Type D: `exact_algebraic_tensor`
# ============================================================================

def _norm_nf_vec(raw: Any, deg: int) -> list[Fraction]:
    if isinstance(raw, (int, str)):
        return [parse_frac(raw)] + [Fraction(0)] * (deg - 1)
    if isinstance(raw, list):
        if len(raw) > deg:
            raise ValueError(f"Number-field coefficient list length {len(raw)} > deg={deg}")
        return [parse_frac(x) for x in raw] + [Fraction(0)] * (deg - len(raw))
    raise ValueError(f"Expected int, rational string, or coeff list, got {raw!r}")


def _trim_rat_list(xs: list[Fraction]) -> list[Fraction]:
    out = xs[:]
    while out and out[-1] == 0:
        out.pop()
    return out


def _encode_idx_little_endian(d: int, idx: list[int]) -> int:
    acc = 0
    for x in reversed(idx):
        acc = x + d * acc
    return acc


def generate_exact_algebraic_tensor(mod_name: str, data: dict[str, Any]) -> str:
    n = int(data["n"])
    d = int(data["d"])
    min_poly_raw = data["min_poly"]
    coeffs = [parse_frac(c) for c in min_poly_raw]
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    deg = len(coeffs) - 1
    if deg < 1:
        raise ValueError("min_poly must have degree >= 1")
    lc = coeffs[-1]
    monic_poly = [c / lc for c in coeffs]

    real_imag = bool(data.get("real_imag", data.get("components") == "real_imag"))
    dNorm = parse_frac(data["norm_denom"])

    entries_raw = data["entries"]
    parsed_entries: list[tuple[int, list[int], Any]] = []
    seen_idx: set[tuple[int, ...]] = set()
    for item in entries_raw:
        idx = [int(x) for x in item[0]]
        if len(idx) != n or any(x < 0 or x >= d for x in idx):
            raise ValueError(f"Invalid tensor index tuple {idx} for n={n}, d={d}")
        idx_t = tuple(idx)
        if idx_t in seen_idx:
            raise ValueError(f"Duplicate tensor index tuple {idx}")
        seen_idx.add(idx_t)
        parsed_entries.append((_encode_idx_little_endian(d, idx), idx, item[1]))

    # Sort deterministically by ExactTensor.encodeIdxList order
    parsed_entries.sort(key=lambda t: t[0])

    min_poly_lean = format_lean_list([format_raw_rat(c) for c in monic_poly], indent=2, per_line=6)
    dNorm_lean = format_raw_rat(dNorm)

    if real_imag:
        entries_lean_items: list[str] = []
        for _, idx, val_raw in parsed_entries:
            if isinstance(val_raw, dict):
                re_raw = val_raw.get("re", 0)
                im_raw = val_raw.get("im", 0)
            elif isinstance(val_raw, (list, tuple)) and len(val_raw) == 2:
                re_raw, im_raw = val_raw[0], val_raw[1]
            else:
                re_raw, im_raw = val_raw, 0
            re_vec = _trim_rat_list(_norm_nf_vec(re_raw, deg))
            im_vec = _trim_rat_list(_norm_nf_vec(im_raw, deg))
            idx_s = "[" + ", ".join(str(x) for x in idx) + "]"
            re_s = "[" + ", ".join(format_raw_rat(c) for c in re_vec) + "]"
            im_s = "[" + ", ".join(format_raw_rat(c) for c in im_vec) + "]"
            entries_lean_items.append(f"({idx_s}, ({re_s}, {im_s}))")

        entries_lean = format_lean_list(entries_lean_items, indent=2, per_line=1)
        return f"""import AmeRecord.KernelRfl
import AmeRecord.RationalSdp
import AmeRecord.ExactTensor

namespace AmeRecord.Certificates.{mod_name}

open AmeRecord

private def rOf (n : Int) (d : Nat := 1) : RawRat := ⟨n, d - 1⟩

def minPoly : List RawRat :=
  {min_poly_lean}

def tensorEntries : List (List Nat × (List RawRat × List RawRat)) :=
  {entries_lean}

theorem tensor_ok :
    checkExactTensorComplexNf {n} {d} minPoly none {dNorm_lean} tensorEntries = true := by
  kernel_rfl

theorem tensor_sound :
    ∃ (hOk : checkNfField minPoly none = true) (hd : 1 ≤ {d}),
      let RS := complexExtRawStarSpec (nfRawStarSpec minPoly none hOk)
      IsExactTensorAme RS.ring {n} {d} hd (evalTensorEntries RS {n} {d} tensorEntries)
        (RS.toVal ([{dNorm_lean}], [])) :=
  checkExactTensorComplexNf_sound {n} {d} minPoly none {dNorm_lean} tensorEntries tensor_ok

end AmeRecord.Certificates.{mod_name}
"""
    else:
        conj_raw = data.get("conj_alpha")
        if conj_raw is None:
            conj_def = "def conjPoly? : Option (List RawRat) := none"
        else:
            conj_vec = _norm_nf_vec(conj_raw, deg)
            conj_list = "[" + ", ".join(format_raw_rat(c) for c in conj_vec) + "]"
            conj_def = f"def conjPoly? : Option (List RawRat) := some {conj_list}"

        entries_lean_items = []
        for _, idx, val_raw in parsed_entries:
            vec = _norm_nf_vec(val_raw, deg)
            idx_s = "[" + ", ".join(str(x) for x in idx) + "]"
            val_s = "[" + ", ".join(format_raw_rat(c) for c in vec) + "]"
            entries_lean_items.append(f"({idx_s}, {val_s})")

        entries_lean = format_lean_list(entries_lean_items, indent=2, per_line=1)
        return f"""import AmeRecord.KernelRfl
import AmeRecord.RationalSdp
import AmeRecord.ExactTensor

namespace AmeRecord.Certificates.{mod_name}

open AmeRecord

private def rOf (n : Int) (d : Nat := 1) : RawRat := ⟨n, d - 1⟩

def minPoly : List RawRat :=
  {min_poly_lean}

{conj_def}

def tensorEntries : List (List Nat × List RawRat) :=
  {entries_lean}

theorem tensor_ok :
    checkExactTensorNf {n} {d} minPoly conjPoly? {dNorm_lean} tensorEntries = true := by
  kernel_rfl

theorem tensor_sound :
    ∃ (hOk : checkNfField minPoly conjPoly? = true) (hd : 1 ≤ {d}),
      let RS := nfRawStarSpec minPoly conjPoly? hOk
      IsExactTensorAme RS.ring {n} {d} hd (evalTensorEntries RS {n} {d} tensorEntries)
        (RS.toVal [{dNorm_lean}]) :=
  checkExactTensorNf_sound {n} {d} minPoly conjPoly? {dNorm_lean} tensorEntries tensor_ok

end AmeRecord.Certificates.{mod_name}
"""


# ============================================================================
# Dispatcher & Audit.lean Emitter
# ============================================================================

def _fq_poly_pow_mod(
    base: list[int], exp: int, mod_low: list[int], p: int, e: int
) -> list[int]:
    acc = [1 % p] + [0] * (e - 1)
    cur = [c % p for c in base]
    rem = exp
    while rem > 0:
        if rem % 2 == 1:
            acc = _fq_mul_poly(acc, cur, mod_low, p)
        rem //= 2
        if rem > 0:
            cur = _fq_mul_poly(cur, cur, mod_low, p)
    return acc


def _fq_poly_trace(px: list[int], mod_low: list[int], p: int, e: int) -> int:
    cur = [c % p for c in px]
    acc = [0] * e
    for _ in range(e):
        acc = _fq_add_poly(acc, cur, p)
        cur = _fq_poly_pow_mod(cur, p, mod_low, p, e)
    return acc[0] % p


def _pack_base_nat(vals: list[int], base: int) -> int:
    acc = 0
    for idx, v in enumerate(vals):
        acc += v * (base ** idx)
    return acc


def _canon_dihedral_mask(A: list[int], n: int) -> int:
    m = 0
    for a in A:
        m |= 1 << a
    all_bits = (1 << n) - 1
    m_neg = 0
    for i in range(n):
        if (m >> i) & 1:
            m_neg |= 1 << ((n - i) % n)
    best = m
    for base_m in (m, m_neg):
        for sh in range(n):
            rot = ((base_m >> sh) | (base_m << (n - sh))) & all_bits
            if rot < best:
                best = rot
    return best


def generate_fq_graph_state(mod_name: str, data: dict[str, Any]) -> str:
    import math

    n = int(data["n"])
    d = int(data["d"])
    q = int(data.get("q", d))
    p = int(data["p"])
    e = int(data["e"])
    k = int(data.get("k", n // 2))

    if n < 1 or d != q or q < 2 or not _is_prime(p) or e < 1 or q != (p ** e):
        raise ValueError(
            f"Invalid fq_graph_state parameters: n={n}, d={d}, q={q}, p={p}, e={e}"
        )
    if k != n // 2:
        raise ValueError(f"Expected balanced cut k = n // 2 ({n // 2}), got {k}")

    # Build exact field tables and Lean field spec
    if e == 1:
        add_tab = [[(x + y) % p for y in range(p)] for x in range(p)]
        mul_tab = [[(x * y) % p for y in range(p)] for x in range(p)]
        mod_mask = 0
        field_defs = f"""theorem fp_ok : checkPrimeFieldInvAny {p} = true := by
  kernel_rfl

def ffSpec : FqGraphFieldSpec {p} {p} := fpGraphFieldSpec {p} fp_ok

private def addTabFn (x y : Nat) : Nat := (x + y) % {p}
private def mulTabFn (x y : Nat) : Nat := (x * y) % {p}"""
    else:
        irred_raw = [int(c) for c in data["irred_poly"]]
        if len(irred_raw) != e + 1:
            raise ValueError(f"Expected irred_poly of length {e + 1}, got {len(irred_raw)}")
        lc = irred_raw[e] % p
        if lc == 0:
            raise ValueError("irred_poly leading coefficient must be nonzero mod p")
        lc_inv = pow(lc, p - 2, p)
        mod_low = [(irred_raw[i] * lc_inv) % p for i in range(e)]
        mod_mask = sum((mod_low[i] % p) * (p ** i) for i in range(e))

        to_poly = [_fq_norm_elem(x, p, e) for x in range(q)]
        add_tab = [
            [_encode_poly_base_p(_fq_add_poly(to_poly[x], to_poly[y], p), p) for y in range(q)]
            for x in range(q)
        ]
        mul_tab = [
            [
                _encode_poly_base_p(_fq_mul_poly(to_poly[x], to_poly[y], mod_low, p), p)
                for y in range(q)
            ]
            for x in range(q)
        ]
        neg_tab = [_encode_poly_base_p([(-c) % p for c in to_poly[x]], p) for x in range(q)]
        inv_tab = [0] * q
        for x in range(1, q):
            found = [y for y in range(1, q) if mul_tab[x][y] == 1]
            if len(found) != 1:
                raise ValueError(f"Element {x} lacks unique inverse in fq_graph_state")
            inv_tab[x] = found[0]
        tr_tab = [_fq_poly_trace(to_poly[x], mod_low, p, e) for x in range(q)]
        tr_witness = next((x for x in range(q) if tr_tab[x] == 1), None)
        if tr_witness is None:
            raise ValueError("Could not find trace-1 witness in F_q")

        mod_low_s = "[" + ", ".join(str(c) for c in mod_low) + "]"
        to_poly_s = format_lean_list(
            ["[" + ", ".join(str(c) for c in row) + "]" for row in to_poly], indent=2, per_line=4
        )
        tr_s = "[" + ", ".join(str(c) for c in tr_tab) + "]"
        add_s = format_lean_list(
            ["[" + ", ".join(str(c) for c in row) + "]" for row in add_tab], indent=2, per_line=1
        )
        mul_s = format_lean_list(
            ["[" + ", ".join(str(c) for c in row) + "]" for row in mul_tab], indent=2, per_line=1
        )
        neg_s = "[" + ", ".join(str(c) for c in neg_tab) + "]"
        inv_s = "[" + ", ".join(str(c) for c in inv_tab) + "]"

        field_defs = f"""private def modLowData : List Nat := {mod_low_s}
private def toPolyData : List (List Nat) :=
  {to_poly_s}
private def trData : List Nat := {tr_s}
private def addData : List (List Nat) :=
  {add_s}
private def mulData : List (List Nat) :=
  {mul_s}
private def negData : List Nat := {neg_s}
private def invData : List Nat := {inv_s}

def fqCert : FqFieldCert where
  p := {p}
  e := {e}
  q := {q}
  modLow := modLowData
  trTab := fun x => trData.getD x 0
  addTab := fun x y => (addData.getD x []).getD y 0
  mulTab := fun x y => (mulData.getD x []).getD y 0
  negTab := fun x => negData.getD x 0
  invTab := fun x => invData.getD x 0
  toPolyTab := fun x => toPolyData.getD x []
  trWitness := {tr_witness}

theorem fqCert_ok : checkFqFieldCert fqCert = true := by
  kernel_rfl

def ffSpec : FqGraphFieldSpec {p} {q} := fqExtGraphFieldSpec fqCert fqCert_ok

private def addTabFn (x y : Nat) : Nat := fqCert.addTab x y
private def mulTabFn (x y : Nat) : Nat := fqCert.mulTab x y"""

    # Determine circulant vs general Gamma matrix
    is_circulant = False
    g_list: list[int] | None = None
    gamma_rows: list[list[int]] | None = None

    if "circulant_first_row" in data and data["circulant_first_row"] is not None:
        cand_g = [int(x) for x in data["circulant_first_row"]]
        if len(cand_g) == n and all(0 <= x < q for x in cand_g) and all(
            cand_g[r] == cand_g[(n - r) % n] for r in range(n)
        ):
            fg = data.get("full_gamma")
            if fg is None or (
                len(fg) == n
                and all(
                    len(fg[i]) == n and all(int(fg[i][j]) == cand_g[(j + n - i) % n] for j in range(n))
                    for i in range(n)
                )
            ):
                is_circulant = True
                g_list = cand_g

    if not is_circulant:
        fg = data.get("full_gamma")
        if fg is None:
            raise ValueError("Non-circulant fq_graph_state certificate requires full_gamma")
        gamma_rows = [[int(x) for x in row] for row in fg]
        if len(gamma_rows) != n or any(len(row) != n for row in gamma_rows):
            raise ValueError("Invalid full_gamma shape")
        for i in range(n):
            for j in range(n):
                if not (0 <= gamma_rows[i][j] < q):
                    raise ValueError(f"full_gamma[{i}][{j}] out of range [0, {q})")
                if gamma_rows[i][j] != gamma_rows[j][i]:
                    raise ValueError(f"full_gamma not symmetric at ({i}, {j})")

    raw_orbits = list(data["cut_orbits"])

    def gamma_at(s_idx: int, a_idx: int) -> int:
        if is_circulant:
            assert g_list is not None
            return g_list[(a_idx + n - s_idx) % n]
        assert gamma_rows is not None
        return gamma_rows[s_idx][a_idx]

    # Validate each orbit's left-inverse & deduplicate dihedral orbits for circulant mode
    packed_orbits: list[str] = []
    seen_dihedral: set[int] = set()
    covered_masks: set[int] = set()
    all_bits = (1 << n) - 1

    for orb_idx, orb in enumerate(raw_orbits):
        A = [int(x) for x in orb["A"]]
        S = [int(x) for x in orb["S"]]
        V = [[int(x) for x in row] for row in orb["V"]]
        if len(A) != k or len(set(A)) != k or any(a < 0 or a >= n for a in A):
            raise ValueError(f"Orbit {orb_idx} invalid A={A}")
        if len(S) != k or len(set(S)) != k or any(s < 0 or s >= n for s in S):
            raise ValueError(f"Orbit {orb_idx} invalid S={S}")
        if not set(A).isdisjoint(set(S)):
            raise ValueError(f"Orbit {orb_idx} has overlapping A and S")
        if len(V) != k or any(len(row) != k or any(v < 0 or v >= q for v in row) for row in V):
            raise ValueError(f"Orbit {orb_idx} invalid V shape or entries")

        # Verify V * Gamma[S, A] == I_k in exact F_q
        for i in range(k):
            for j in range(k):
                acc = 0
                for l in range(k):
                    acc = add_tab[acc][mul_tab[V[i][l]][gamma_at(S[l], A[j])]]
                expected = 1 if i == j else 0
                if acc != expected:
                    raise ValueError(
                        f"Orbit {orb_idx} failed V*Gamma[S,A]=I at ({i},{j}): got {acc}, expected {expected}"
                    )

        mA = 0
        for a in A:
            mA |= 1 << a

        if is_circulant:
            canon = _canon_dihedral_mask(A, n)
            if canon in seen_dihedral:
                continue
            seen_dihedral.add(canon)
            m_neg = 0
            for i in range(n):
                if (mA >> i) & 1:
                    m_neg |= 1 << ((n - i) % n)
            for base_m in (mA, m_neg):
                for sh in range(n):
                    covered_masks.add(((base_m >> sh) | (base_m << (n - sh))) & all_bits)
        else:
            covered_masks.add(mA)

        ap = _pack_base_nat(A, n)
        sp = _pack_base_nat(S, n)
        v_rows_packed = [_pack_base_nat(row, q) for row in V]
        v_str = "[" + ", ".join(str(v) for v in v_rows_packed) + "]"
        packed_orbits.append(f"({ap}, {sp}, {v_str})")

    expected_cuts = math.comb(n, k)
    if len(covered_masks) != expected_cuts or any(
        m.bit_count() != k for m in covered_masks
    ):
        raise ValueError(
            f"Orbit cut coverage mismatch: covered {len(covered_masks)} of C({n},{k})={expected_cuts}"
        )

    chunk_size = 100
    chunk_defs: list[str] = []
    chunk_names: list[str] = []
    chunk_theorems: list[str] = []

    use_swar = False
    if is_circulant and p == 2 and q in (2, 4, 8):
        swar_ok = (2 ** e == q) and (mod_mask < q) and all(
            add_tab[x][y] == (x ^ y) for x in range(q) for y in range(q)
        )
        if swar_ok and q >= 4:
            for x in range(q):
                sh = x << 1
                hi = (sh >> e) & 1
                lo = sh & (q - 1)
                m2 = lo ^ (mod_mask if hi == 1 else 0)
                if m2 != mul_tab[2][x]:
                    swar_ok = False
                    break
            if swar_ok and q == 8 and mul_tab[2][2] != 4:
                swar_ok = False
        use_swar = swar_ok

    g_pack = 0
    if is_circulant:
        assert g_list is not None
        g_pack = sum((g_list[r] & 0xF) << (4 * r) for r in range(n))

    for ci, start in enumerate(range(0, len(packed_orbits), chunk_size)):
        cname = f"orb_{ci}"
        chunk_names.append(cname)
        chunk_body = format_lean_list(packed_orbits[start : start + chunk_size], indent=2, per_line=1)
        chunk_defs.append(f"private def {cname} : List (Nat × Nat × List Nat) :=\n  {chunk_body}")
        if use_swar:
            chk_call = f"checkCircOrbitsChunkSwar {n} {k} {q} {mod_mask} {e} {g_pack} {cname} = true"
        elif is_circulant:
            chk_call = f"checkCircOrbitsChunkGen {n} {k} {q} addTabFn mulTabFn gList {cname} = true"
        else:
            chk_call = f"checkGeneralOrbitsChunk {n} {k} {q} addTabFn mulTabFn gammaRows {cname} = true"
        chunk_theorems.append(
            f"private theorem {cname}_ok : {chk_call} := by\n  kernel_rfl"
        )

    chunks_list_s = "[" + ", ".join(chunk_names) + "]"

    # Build clean case-peeling proof over `orbitChunks`
    peel_lines = ["  intro ch hch", "  dsimp only [orbitChunks] at hch"]
    indent = "  "
    for cname in chunk_names:
        peel_lines.append(f"{indent}cases hch with")
        peel_lines.append(f"{indent}| head => exact {cname}_ok")
        peel_lines.append(f"{indent}| tail _ hch =>")
        indent += "  "
    peel_lines.append(f"{indent}exact nomatch hch")
    chunks_ok_body = "\n".join(peel_lines)

    chunks_defs_block = "\n\n".join(chunk_defs)
    chunk_thms_block = "\n\n".join(chunk_theorems)

    if is_circulant:
        assert g_list is not None
        g_list_s = "[" + ", ".join(str(x) for x in g_list) + "]"
        if use_swar:
            hdr_thm = (
                f"theorem hdr_ok : checkCircHeaderSwar {n} {k} {q} {mod_mask} {e} ffSpec gList {g_pack} = true := by\n"
                f"  kernel_rfl"
            )
            chk_pred = f"checkCircOrbitsChunkSwar {n} {k} {q} {mod_mask} {e} {g_pack}"
            ame_proof = f"checkCircFqGraphSwar_of_chunks (hSym := gSym_ok) hdr_ok true orbitChunks chunks_ok trie_ok"
        else:
            hdr_thm = (
                f"theorem hdr_ok : checkCircHeaderGen {n} {k} {q} addTabFn mulTabFn ffSpec gList = true := by\n"
                f"  kernel_rfl"
            )
            chk_pred = f"checkCircOrbitsChunkGen {n} {k} {q} addTabFn mulTabFn gList"
            ame_proof = f"checkCircFqGraphGen_of_chunks (hSym := gSym_ok) hdr_ok true orbitChunks chunks_ok trie_ok"

        graph_block = f"""def gList : List Nat := {g_list_s}

theorem gSym_ok : checkCirculantSym {n} {q} gList = true := by
  kernel_rfl

{hdr_thm}

{chunks_defs_block}

{chunk_thms_block}

def orbitChunks : List (List (Nat × Nat × List Nat)) := {chunks_list_s}

private theorem chunks_ok :
    ∀ ch ∈ orbitChunks, {chk_pred} ch = true := by
{chunks_ok_body}

theorem trie_ok :
    BitTrie.sub (combTrieBal {k} ({n} - {k}))
      (mergeTries ({n} + 1) (collectRots {n} {n}
        (mergeTries (orbitChunks.length + 1)
          (orbitChunks.map (fun ch => trieOfOrbitChunk {n} {k} true ch .empty))))) = true := by
  kernel_rfl

theorem graph_ame :
    IsFqGraphAme ffSpec (circulantGraphData {n} ffSpec gList gSym_ok) :=
  {ame_proof}"""
    else:
        assert gamma_rows is not None
        gamma_s = format_lean_list(
            ["[" + ", ".join(str(x) for x in row) + "]" for row in gamma_rows],
            indent=2,
            per_line=1,
        )
        chk_pred = f"checkGeneralOrbitsChunk {n} {k} {q} addTabFn mulTabFn gammaRows"
        graph_block = f"""def gammaRows : List (List Nat) :=
  {gamma_s}

theorem gammaSym_ok : checkGeneralGammaSym {n} {q} gammaRows = true := by
  kernel_rfl

theorem hdr_ok :
    checkGeneralHeader {n} {k} {q} addTabFn mulTabFn ffSpec gammaRows = true := by
  kernel_rfl

{chunks_defs_block}

{chunk_thms_block}

def orbitChunks : List (List (Nat × Nat × List Nat)) := {chunks_list_s}

private theorem chunks_ok :
    ∀ ch ∈ orbitChunks, {chk_pred} ch = true := by
{chunks_ok_body}

theorem trie_ok :
    BitTrie.sub (combTrieBal {k} ({n} - {k}))
      (mergeTries (orbitChunks.length + 1)
        (orbitChunks.map (fun ch => trieOfOrbitChunk {n} {k} false ch .empty))) = true := by
  kernel_rfl

theorem graph_ame :
    IsFqGraphAme ffSpec (generalGraphData {n} ffSpec gammaRows gammaSym_ok) :=
  checkGeneralFqGraph_of_chunks (hSym := gammaSym_ok) hdr_ok orbitChunks chunks_ok trie_ok"""

    return f"""import AmeRecord.KernelRfl
import AmeRecord.FqGraphState

namespace AmeRecord.Certificates.{mod_name}

open AmeRecord

{field_defs}

{graph_block}

end AmeRecord.Certificates.{mod_name}
"""


GENERATORS = {
    "hsd_mds_fq2": generate_hsd_mds_fq2,
    "additive_fq_graph": generate_additive_fq_graph,
    "rational_shadow": generate_rational_shadow,
    "rational_sdp_dual": generate_rational_sdp_dual,
    "mixed_phase_kitamura": generate_mixed_phase_kitamura,
    "fq_graph_state": generate_fq_graph_state,
    "exact_algebraic_tensor": generate_exact_algebraic_tensor,
}


def generate_audit_file(mod_entries: list[tuple[str, str, str]]) -> str:
    imports = [
        "import AmeRecord.KernelRfl",
        "import AmeRecord.FiniteField",
        "import AmeRecord.HsdMds",
        "import AmeRecord.RationalSdp",
        "import AmeRecord.MixedPhase",
        "import AmeRecord.FqGraphState",
        "import AmeRecord.ExactTensor",
    ]
    for mod_name, _, _ in mod_entries:
        imports.append(f"import AmeRecord.Certificates.{mod_name}")

    manifest_items = [
        f"({json.dumps(fname)}, {json.dumps(ctype)})" for _, fname, ctype in mod_entries
    ]
    manifest_lean = format_lean_list(manifest_items, indent=2, per_line=1)

    return (
        "\n".join(imports)
        + f"""

namespace AmeRecord.Audit

/-- Number of promoted JSON certificates verified and compiled into this module. -/
def promotedCertificateCount : Nat := {len(mod_entries)}

/-- Manifest of `(filename, cert_type)` pairs audited at generation time. -/
def promotedManifest : List (String × String) :=
  {manifest_lean}

end AmeRecord.Audit
"""
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate Lean 4 audit modules from promoted certificates")
    parser.add_argument(
        "--cert-dir",
        type=Path,
        default=REPO_ROOT / "certificates",
        help="Directory containing promoted *.json certificates",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=REPO_ROOT / "lean" / "AmeRecord" / "Certificates",
        help="Output directory for generated per-certificate .lean modules",
    )
    parser.add_argument(
        "--audit-file",
        type=Path,
        default=REPO_ROOT / "lean" / "AmeRecord" / "Audit.lean",
        help="Output path for AmeRecord/Audit.lean",
    )
    args = parser.parse_args()

    cert_dir: Path = args.cert_dir
    out_dir: Path = args.out_dir
    audit_file: Path = args.audit_file

    out_dir.mkdir(parents=True, exist_ok=True)
    # Remove previously generated files in out_dir so stale modules never linger
    for stale in out_dir.glob("*.lean"):
        stale.unlink()

    json_files = sorted(p for p in cert_dir.glob("*.json") if p.is_file()) if cert_dir.exists() else []

    used_names: set[str] = set()
    mod_entries: list[tuple[str, str, str]] = []

    for cert_path in json_files:
        data = json.loads(cert_path.read_text(), parse_float=reject_float)
        ctype = data.get("type") or data.get("cert_type")
        if ctype not in GENERATORS:
            raise ValueError(f"{cert_path.name}: unsupported certificate type {ctype!r}")
        mod_name = sanitize_mod_name(cert_path.stem, used_names)
        lean_src = GENERATORS[ctype](mod_name, data)
        (out_dir / f"{mod_name}.lean").write_text(lean_src)
        mod_entries.append((mod_name, cert_path.name, str(ctype)))

    audit_file.parent.mkdir(parents=True, exist_ok=True)
    audit_file.write_text(generate_audit_file(mod_entries))

    print(
        json.dumps(
            {
                "cert_dir": str(cert_dir),
                "generated_count": len(mod_entries),
                "modules": [m for m, _, _ in mod_entries],
                "audit_file": str(audit_file),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
