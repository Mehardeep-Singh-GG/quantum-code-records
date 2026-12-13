#!/usr/bin/env python3
"""
Exact Rational Wreath-Product Symplectic-Terwilliger + Level-2 SDP Builders for:
  - d = 2: S_3 wr S_n (Munne-Nemec-Huber Theorem 22 + Proj)
  - d = 4: Sp(4, 2) wr S_n (15 non-identity 2-qubit Hermitian Paulis, srg(15, 6, 1, 3) + Proj + PT3 + W^{(3)})
  - d = 3: SL(2, 3) wr S_n (8 non-identity Weyl-Heisenberg operators, exact eta_Delta phase law,
           S_3 x (c_+ <-> c_-) global conjugation symmetry + Proj + PT3 + W^{(3)}, pure Q congruence)

100% exact Fraction arithmetic throughout construction; zero floating-point approximations.
"""

from __future__ import annotations

import ctypes
import functools
import math
from collections.abc import Mapping
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
import sympy as sp
from polish_and_certify import ExactBlockSDP, exact_rref_dict_rows


def parity_sign(e: int) -> int:
    return -1 if (e & 1) else 1


def binom(n: int, r: int) -> int:
    if n < 0 or r < 0 or r > n:
        return 0
    return math.comb(n, r)


@functools.lru_cache(maxsize=None)
def beta_coeff(i: int, j: int, k: int, m: int, t: int) -> int:
    if t < 0 or m - 2 * k < 0:
        return 0
    s = 0
    for u in range(t, m - k + 1):
        term = (
            binom(u, t)
            * binom(m - 2 * k, m - k - u)
            * binom(m - k - u, i - u)
            * binom(m - k - u, j - u)
        )
        if term:
            s += parity_sign(t - u) * term
    return s


def krawtchouk(j: int, i: int, n: int, q: int) -> int:
    s = 0
    for alpha in range(0, min(i, j) + 1):
        if j - alpha <= n - i:
            s += parity_sign(alpha) * ((q - 1) ** (j - alpha)) * binom(i, alpha) * binom(n - i, j - alpha)
    return s


def rains_shadow_coeffs(n: int, d: int) -> List[List[Fraction]]:
    """
    Exact coefficients M_sh[j][i] such that for ANY n-qudit state rho in (C^d)^{\\otimes n},
    the Rains shadow enumerator S_j(rho) = sum_{i=0}^n M_sh[j][i] * A_i(rho) >= 0,
    derived from the polynomial transform:
      S^{(d)}(x, y) = A( ((d - 1) x + (d + 1) y) / d,  (y - x) / d ).
    """
    denom = Fraction(d ** n, 1)
    M_sh = [[Fraction(0) for _ in range(n + 1)] for _ in range(n + 1)]
    for i in range(n + 1):
        for a in range(n - i + 1):
            c1 = binom(n - i, a) * ((d - 1) ** (n - i - a)) * ((d + 1) ** a)
            for b in range(i + 1):
                c2 = binom(i, b) * parity_sign(i - b)
                M_sh[a + b][i] += Fraction(c1 * c2, 1) / denom
    return M_sh


def compute_pure_ame_weights(n: int, d: int) -> Tuple[List[Fraction], List[Fraction]]:
    """
    Solves uniquely in exact Q for the pure-state Shor-Laflamme weights A_0..A_n
    (A_0 = 1, A_{1..delta-1} = 0, MacWilliams B_j = A_j) and exact Rains shadows S_0..S_n.
    """
    delta = (n // 2) + 1
    q = d * d
    dn = Fraction(d ** n, 1)
    unknowns = list(range(delta, n + 1))
    m_u = len(unknowns)
    eq_rows: List[Tuple[Dict[int, Fraction], Fraction]] = []
    for j in range(n + 1):
        coeffs: Dict[int, Fraction] = {}
        for idx, w in enumerate(unknowns):
            val = Fraction(krawtchouk(j, w, n, q), 1) / dn - (Fraction(1) if w == j else Fraction(0))
            if val != 0:
                coeffs[idx] = val
        rhs = (Fraction(1) if j == 0 else Fraction(0)) - Fraction(krawtchouk(j, 0, n, q), 1) / dn
        eq_rows.append((coeffs, rhs))

    consistent, piv_cols, piv_exprs, _ = exact_rref_dict_rows(eq_rows, m_u)
    assert consistent and len(piv_cols) == m_u, f"A_w underdetermined for AME({n},{d})"
    A = [Fraction(1)] + [Fraction(0)] * (delta - 1) + [piv_exprs[idx][0] for idx in range(m_u)]
    for j in range(n + 1):
        Bj = sum((Fraction(krawtchouk(j, w, n, q), 1) / dn) * A[w] for w in range(n + 1))
        assert Bj == A[j], f"MacWilliams mismatch at j={j}"

    M_sh = rains_shadow_coeffs(n, d)
    S = [sum(M_sh[j][i] * A[i] for i in range(n + 1)) for j in range(n + 1)]
    return A, S


# ============================================================================
# Shared Polynomial Helpers for W^{(3)} in Q(omega), omega^2 + omega + 1 = 0
# ============================================================================
# i*sqrt(3) == 1 + 2*omega exactly inside Q(omega)!
_Z_QW = (Fraction(0), Fraction(0))
_O_QW = (Fraction(1), Fraction(0))


def _qw_add(x: Tuple[Fraction, Fraction], y: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
    return (x[0] + y[0], x[1] + y[1])


def _qw_mul(x: Tuple[Fraction, Fraction], y: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def _load_w3poly_lib() -> Any:
    so_path = Path(__file__).resolve().parent / "libw3poly.dylib"
    if not so_path.exists():
        return None
    try:
        lib = ctypes.CDLL(str(so_path))
        u64_p = ctypes.POINTER(ctypes.c_uint64)
        i64_p = ctypes.POINTER(ctypes.c_int64)
        i32_p = ctypes.POINTER(ctypes.c_int32)
        lib.w3_poly_mul_qw_i256.argtypes = [
            ctypes.c_int32, u64_p,
            u64_p, u64_p, u64_p, i64_p,
            u64_p, u64_p, u64_p, i64_p,
            ctypes.c_int32, u64_p,
            u64_p, u64_p, u64_p, i64_p,
            u64_p, u64_p, u64_p, i64_p,
        ]
        lib.w3_poly_mul_qw_i256.restype = ctypes.c_int32
        lib.w3_poly_last_max_bits.argtypes = []
        lib.w3_poly_last_max_bits.restype = ctypes.c_int32
        lib.w3_poly_copy_out_i256.argtypes = [
            u64_p,
            u64_p, u64_p, u64_p, i64_p,
            u64_p, u64_p, u64_p, i64_p,
        ]
        lib.w3_poly_copy_out_i256.restype = None
        lib.w3_varmap_init.argtypes = [ctypes.c_int32, u64_p, i32_p, ctypes.c_int32]
        lib.w3_varmap_init.restype = None
        lib.w3_poly_mul_project_d4_i256.argtypes = [
            ctypes.c_int32, u64_p,
            u64_p, u64_p, u64_p, i64_p,
            u64_p, u64_p, u64_p, i64_p,
            ctypes.c_int32, u64_p,
            u64_p, u64_p, u64_p, i64_p,
            u64_p, u64_p, u64_p, i64_p,
        ]
        lib.w3_poly_mul_project_d4_i256.restype = ctypes.c_int32
        lib.w3_poly_project_copy_out_i256.argtypes = [
            i32_p,
            u64_p, u64_p, u64_p, i64_p,
            u64_p, u64_p, u64_p, i64_p,
        ]
        lib.w3_poly_project_copy_out_i256.restype = None
        return lib
    except OSError:
        return None


_W3_LIB = _load_w3poly_lib()
_U64_P = ctypes.POINTER(ctypes.c_uint64)
_I64_P = ctypes.POINTER(ctypes.c_int64)
_I32_P = ctypes.POINTER(ctypes.c_int32)
_PACK_DICT_CACHE: Dict[int, Tuple[Any, int, Any]] = {}
_M64 = 0xFFFFFFFFFFFFFFFF


def _split_i256_arrs(vals: List[int]) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    return (
        np.array([x & _M64 for x in vals], dtype=np.uint64),
        np.array([(x >> 64) & _M64 for x in vals], dtype=np.uint64),
        np.array([(x >> 128) & _M64 for x in vals], dtype=np.uint64),
        np.array([x >> 192 for x in vals], dtype=np.int64),
    )


class _QPoly(Mapping):
    """
    Lazy packed-key 256-bit integer polynomial over Q(omega) backed by C++ I256 / Python int.
    Avoids materializing Fraction objects and exponent tuples across intermediate products.
    """

    __slots__ = ("nvars", "shifts", "denom", "k_arr", "r0", "r1", "max_abs", "_dict")

    def __init__(
        self,
        nvars: int,
        denom: int,
        k_arr: np.ndarray,
        r0: Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray],
        r1: Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray],
        max_abs: int,
    ) -> None:
        self.nvars = nvars
        self.shifts = tuple(7 * i for i in range(nvars))
        self.denom = denom
        self.k_arr = k_arr
        self.r0 = r0
        self.r1 = r1
        self.max_abs = max_abs
        self._dict: Optional[Dict[Tuple[int, ...], Tuple[Fraction, Fraction]]] = None

    def _materialize(self) -> Dict[Tuple[int, ...], Tuple[Fraction, Fraction]]:
        if self._dict is not None:
            return self._dict
        D = self.denom
        shifts = self.shifts
        a0, a1, a2, a3 = self.r0
        b0, b1, b2, b3 = self.r1
        out: Dict[Tuple[int, ...], Tuple[Fraction, Fraction]] = {}
        for pk, w0, w1, w2, w3, u0, u1, u2, u3 in zip(
            self.k_arr.tolist(),
            a0.tolist(), a1.tolist(), a2.tolist(), a3.tolist(),
            b0.tolist(), b1.tolist(), b2.tolist(), b3.tolist(),
        ):
            r0 = (w3 << 192) | (w2 << 128) | (w1 << 64) | w0
            r1 = (u3 << 192) | (u2 << 128) | (u1 << 64) | u0
            if r0 or r1:
                out[tuple((pk >> sh) & 127 for sh in shifts)] = (Fraction(r0, D), Fraction(r1, D))
        self._dict = out
        return out

    def __len__(self) -> int:
        return int(self.k_arr.shape[0])

    def __bool__(self) -> bool:
        return self.k_arr.shape[0] > 0

    def __iter__(self):
        return iter(self._materialize())

    def __getitem__(self, key: Tuple[int, ...]) -> Tuple[Fraction, Fraction]:
        return self._materialize()[key]

    def items(self):
        return self._materialize().items()


def _pack_poly_to_arrays(A: Mapping) -> Optional[Tuple[int, int, np.ndarray, Any, Any, int]]:
    if isinstance(A, _QPoly):
        if len(A) == 0:
            return None
        return (A.nvars, A.denom, A.k_arr, A.r0, A.r1, A.max_abs)
    if not A:
        return None
    aid = id(A)
    cached = _PACK_DICT_CACHE.get(aid)
    if cached is not None and cached[0] is A and cached[1] == len(A):
        return cached[2]
    k0 = next(iter(A))
    nvars = len(k0)
    shifts = tuple(7 * i for i in range(nvars))
    la = 1
    for v0, v1 in A.values():
        la = math.lcm(la, v0.denominator, v1.denominator)
    k_list: List[int] = []
    x0_list: List[int] = []
    x1_list: List[int] = []
    max_abs = 0
    for k, (v0, v1) in A.items():
        if v0 or v1:
            pk = 0
            for e, sh in zip(k, shifts):
                pk |= e << sh
            x0 = v0.numerator * (la // v0.denominator)
            x1 = v1.numerator * (la // v1.denominator)
            k_list.append(pk)
            x0_list.append(x0)
            x1_list.append(x1)
            mx = max(abs(x0), abs(x1))
            if mx > max_abs:
                max_abs = mx
    if not k_list:
        return None
    if max_abs.bit_length() >= 254 or nvars > 9:
        out = (nvars, la, k_list, None, None, max_abs)  # type: ignore[assignment]
    else:
        out = (
            nvars,
            la,
            np.array(k_list, dtype=np.uint64),
            _split_i256_arrs(x0_list),
            _split_i256_arrs(x1_list),
            max_abs,
        )
    if len(A) >= 20:
        if len(_PACK_DICT_CACHE) >= 2048:
            _PACK_DICT_CACHE.clear()
        _PACK_DICT_CACHE[aid] = (A, len(A), out)
    return out


def _poly_mul_qw(
    A: Mapping,
    B: Mapping,
) -> Mapping:
    if not A or not B:
        return {}
    pa = _pack_poly_to_arrays(A)
    pb = _pack_poly_to_arrays(B)
    if pa is None or pb is None:
        return {}
    nvars, la, kA, a0t, a1t, maxA = pa
    _, lb, kB, b0t, b1t, maxB = pb

    if (
        _W3_LIB is not None
        and a0t is not None
        and b0t is not None
        and nvars <= 9
        and (maxA.bit_length() + maxB.bit_length() + 24 <= 253)
    ):
        nout = _W3_LIB.w3_poly_mul_qw_i256(
            int(kA.shape[0]),
            kA.ctypes.data_as(_U64_P),
            a0t[0].ctypes.data_as(_U64_P), a0t[1].ctypes.data_as(_U64_P), a0t[2].ctypes.data_as(_U64_P), a0t[3].ctypes.data_as(_I64_P),
            a1t[0].ctypes.data_as(_U64_P), a1t[1].ctypes.data_as(_U64_P), a1t[2].ctypes.data_as(_U64_P), a1t[3].ctypes.data_as(_I64_P),
            int(kB.shape[0]),
            kB.ctypes.data_as(_U64_P),
            b0t[0].ctypes.data_as(_U64_P), b0t[1].ctypes.data_as(_U64_P), b0t[2].ctypes.data_as(_U64_P), b0t[3].ctypes.data_as(_I64_P),
            b1t[0].ctypes.data_as(_U64_P), b1t[1].ctypes.data_as(_U64_P), b1t[2].ctypes.data_as(_U64_P), b1t[3].ctypes.data_as(_I64_P),
        )
        if nout == 0:
            return {}
        kO = np.empty(nout, dtype=np.uint64)
        r0w0 = np.empty(nout, dtype=np.uint64); r0w1 = np.empty(nout, dtype=np.uint64); r0w2 = np.empty(nout, dtype=np.uint64); r0w3 = np.empty(nout, dtype=np.int64)
        r1w0 = np.empty(nout, dtype=np.uint64); r1w1 = np.empty(nout, dtype=np.uint64); r1w2 = np.empty(nout, dtype=np.uint64); r1w3 = np.empty(nout, dtype=np.int64)
        _W3_LIB.w3_poly_copy_out_i256(
            kO.ctypes.data_as(_U64_P),
            r0w0.ctypes.data_as(_U64_P), r0w1.ctypes.data_as(_U64_P), r0w2.ctypes.data_as(_U64_P), r0w3.ctypes.data_as(_I64_P),
            r1w0.ctypes.data_as(_U64_P), r1w1.ctypes.data_as(_U64_P), r1w2.ctypes.data_as(_U64_P), r1w3.ctypes.data_as(_I64_P),
        )
        max_bits = int(_W3_LIB.w3_poly_last_max_bits())
        max_out_val = (1 << max_bits) if max_bits > 0 else 0
        return _QPoly(nvars, la * lb, kO, (r0w0, r0w1, r0w2, r0w3), (r1w0, r1w1, r1w2, r1w3), max_out_val)

    # Pure-Python exact fallback (arbitrary bit width / >9 vars)
    shifts = tuple(7 * i for i in range(nvars))
    if isinstance(A, _QPoly):
        A = A._materialize()
    if isinstance(B, _QPoly):
        B = B._materialize()
    res: Dict[Tuple[int, ...], Tuple[Fraction, Fraction]] = {}
    for k1, v1 in A.items():
        if v1 == _Z_QW:
            continue
        r0, r1 = v1
        for k2, v2 in B.items():
            if v2 == _Z_QW:
                continue
            key = tuple(a + b for a, b in zip(k1, k2))
            p0 = r0 * v2[0] - r1 * v2[1]
            p1 = r0 * v2[1] + r1 * v2[0] - r1 * v2[1]
            cur = res.get(key)
            if cur is None:
                res[key] = (p0, p1)
            else:
                res[key] = (cur[0] + p0, cur[1] + p1)
    return {k: v for k, v in res.items() if v != _Z_QW}


def _poly_pow_table_qw(
    base: Dict[Tuple[int, ...], Tuple[Fraction, Fraction]],
    max_exp: int,
    nvars: int,
) -> List[Dict[Tuple[int, ...], Tuple[Fraction, Fraction]]]:
    pows: List[Dict[Tuple[int, ...], Tuple[Fraction, Fraction]]] = [{tuple([0] * nvars): _O_QW}]
    for _ in range(max_exp):
        pows.append(_poly_mul_qw(pows[-1], base))
    return pows


# ============================================================================
# 1. QUBITS (d = 2, Q = 4, S_3 wr S_n)
# ============================================================================

@functools.lru_cache(maxsize=None)
def _floc_d2(t: int, p: int, a: int) -> int:
    if t < a:
        return 0
    s = 0
    for g in range(max(0, p - (t - a)), min(a, p) + 1):
        s += parity_sign(a - g) * binom(a, g) * binom(t - a, p - g) * (2 ** (t - a - p + g))
    return s


def alpha_d2_rational(i: int, j: int, t: int, p: int, a: int, k: int, n: int) -> Fraction:
    if t < a:
        return Fraction(0)
    b = beta_coeff(i - a, j - a, k - a, n - a, t - a)
    if b == 0:
        return Fraction(0)
    floc = _floc_d2(t, p, a)
    if floc == 0:
        return Fraction(0)
    exp3 = (i // 2) + (j // 2) - t
    f3 = Fraction(3 ** exp3, 1) if exp3 >= 0 else Fraction(1, 3 ** (-exp3))
    return Fraction(b * floc, 1) * f3


def gamma_d2(i: int, j: int, t: int, p: int, n: int) -> int:
    c0 = n - i - j + t
    if p < 0 or t - p < 0 or i - t < 0 or j - t < 0 or c0 < 0:
        return 0
    mult = math.factorial(n) // (
        math.factorial(p) * math.factorial(t - p) * math.factorial(i - t) * math.factorial(j - t) * math.factorial(c0)
    )
    return (3 ** (i + j - t)) * (2 ** (t - p)) * mult


def build_d2_ame_sdp(
    n: int,
    include_complement: bool = True,
    include_signed_complement: bool = False,
    include_proj_all: bool = True,
    include_shadow: bool = True,
) -> ExactBlockSDP:
    delta = (n // 2) + 1
    q = 4
    A_w, S_k = compute_pure_ame_weights(n, 2)
    sdp = ExactBlockSDP(
        f"AME({n},2)",
        {
            "n": n,
            "d": 2,
            "delta": delta,
            "symmetry_algebra": f"S3_wr_S{n}",
            "include_proj": include_proj_all,
            "include_pt3": False,
        },
    )

    orbit_to_var: Dict[Tuple[int, Tuple[int, int, int]], int] = {}

    def get_var(i: int, j: int, t: int, p: int) -> Optional[int]:
        k3 = i + j - t - p
        if (t - p) & 1:
            return None
        if (0 < i < delta) or (0 < j < delta) or (0 < k3 < delta):
            return None
        w_sorted = tuple(sorted((i, j, k3)))
        key = (t - p, (w_sorted[0], w_sorted[1], w_sorted[2]))
        if key not in orbit_to_var:
            orbit_to_var[key] = sdp.add_var(f"x_tp{t-p}_{w_sorted[0]}_{w_sorted[1]}_{w_sorted[2]}")
        return orbit_to_var[key]

    for i in range(n + 1):
        for j in range(i, n + 1):
            for t in range(max(0, i + j - n), i + 1):
                for p in range(0, t + 1):
                    get_var(i, j, t, p)

    v00 = get_var(0, 0, 0, 0)
    assert v00 is not None
    sdp.add_equality("norm_00", {v00: Fraction(1)}, Fraction(1))

    # Subsystem projector identities for s in [delta..n] (or s=n only if include_proj_all=False)
    s_range = range(delta, n + 1) if include_proj_all else (n,)
    for s in s_range:
        for i in [0] + list(range(delta, s + 1)):
            coeffs: Dict[int, Fraction] = {}
            for j in range(n + 1):
                for t in range(max(0, i + j - n), min(i, j) + 1):
                    c0 = n - i - j + t
                    if c0 < n - s:
                        continue
                    mult_c0 = binom(c0, n - s)
                    for p in range(0, t + 1):
                        v = get_var(i, j, t, p)
                        if v is not None:
                            coeffs[v] = coeffs.get(v, Fraction(0)) + Fraction(mult_c0 * gamma_d2(i, j, t, p, n))
            vi0 = get_var(i, 0, 0, 0)
            if vi0 is not None:
                rhs_coeff = Fraction(binom(n - i, s - i) * (2 ** (2 * s - n)) * gamma_d2(i, 0, 0, 0, n))
                coeffs[vi0] = coeffs.get(vi0, Fraction(0)) - rhs_coeff
            if any(val != 0 for val in coeffs.values()):
                sdp.add_equality(f"proj_{s}_{i}", coeffs, Fraction(0))

    # MacWilliams B_j = A_j and Rains shadow pre-check
    M_sh = rains_shadow_coeffs(n, 2)
    has_neg_shadow = any(sk < 0 for sk in S_k) or any(((n - j) & 1) and S_k[j] != 0 for j in range(n + 1))
    for j in range(n + 1):
        mw_coeffs: Dict[int, Fraction] = {}
        sh_coeffs: Dict[int, Fraction] = {}
        for i in range(n + 1):
            vi0 = get_var(i, 0, 0, 0)
            if vi0 is None:
                continue
            gi = gamma_d2(i, 0, 0, 0, n)
            kji = krawtchouk(j, i, n, q)
            mw_coeffs[vi0] = mw_coeffs.get(vi0, Fraction(0)) + Fraction(kji * gi, 2 ** n)
            sh_coeffs[vi0] = sh_coeffs.get(vi0, Fraction(0)) + M_sh[j][i] * gi
        vj0 = get_var(j, 0, 0, 0)
        if vj0 is not None:
            mw_coeffs[vj0] = mw_coeffs.get(vj0, Fraction(0)) - Fraction(gamma_d2(j, 0, 0, 0, n))
        if any(val != 0 for val in mw_coeffs.values()):
            sdp.add_equality(f"macwilliams_{j}", mw_coeffs, Fraction(0))
        if include_shadow and has_neg_shadow and any(val != 0 for val in sh_coeffs.values()):
            if (n - j) & 1:
                sdp.add_equality(f"shadow_odd_{j}", sh_coeffs, Fraction(0))
            else:
                sdp.add_inequality(f"shadow_even_{j}", sh_coeffs, Fraction(0))

    # Terwilliger PSD blocks matching cleanroom_terwilliger labels: primal_{a}_{k}, comp_{a}_{k}
    for a in range(n + 1):
        for k in range(a, (n + a) // 2 + 1):
            w_all = list(range(k, n + a - k + 1))
            act_p = [i for i in w_all if i == 0 or i >= delta]
            act_c = [i for i in w_all if not (a == 0 and k == 0 and i == 0)]

            def fill_block2(indices: List[int], mode: str, blk_name: str) -> None:
                dim = len(indices)
                if dim == 0:
                    return
                blk = sdp.add_block(blk_name, dim)
                blk.clean_diag = [Fraction(3 ** ((i + 1) // 2), 1) for i in indices]
                for r_idx, i in enumerate(indices):
                    for c_idx in range(r_idx, dim):
                        j = indices[c_idx]
                        for t in range(max(a, i + j - n), min(i, j) + 1):
                            for p in range(0, t + 1):
                                alp = alpha_d2_rational(i, j, t, p, a, k, n)
                                if alp == 0:
                                    continue
                                v = get_var(i, j, t, p)
                                k3 = i + j - t - p
                                vk3 = get_var(k3, 0, 0, 0)
                                if mode == "primal":
                                    if v is not None:
                                        blk.add_var(v, r_idx, c_idx, alp)
                                elif mode == "comp":
                                    if v is not None:
                                        blk.add_var(v, r_idx, c_idx, -alp)
                                    if vk3 is not None:
                                        blk.add_var(vk3, r_idx, c_idx, alp)
                                elif mode == "scomp":
                                    if v is not None:
                                        blk.add_var(v, r_idx, c_idx, -alp)
                                    if vk3 is not None:
                                        blk.add_var(vk3, r_idx, c_idx, parity_sign(t - p) * alp)

            fill_block2(act_p, "primal", f"primal_{a}_{k}")
            if include_complement:
                fill_block2(act_c, "comp", f"comp_{a}_{k}")
            if include_signed_complement:
                fill_block2(act_c, "scomp", f"scomp_{a}_{k}")
    return sdp


# ============================================================================
# 2. QUQUADS (d = 4, Q = 16, Sp(4, 2) wr S_n)
# ============================================================================

@functools.lru_cache(maxsize=None)
def _poly_table_d4(a0: int, a1: int, a2: int) -> Dict[Tuple[int, int, int], int]:
    """
    Exact generating polynomial coefficients for Sp(4, 2):
      (X0 + 6 X1 + 8 X2)^a0 * (X0 + X1 - 2 X2)^a1 * (X0 - 3 X1 + 2 X2)^a2
    """
    if a0 == 0 and a1 == 0 and a2 == 0:
        return {(0, 0, 0): 1}
    if a0 > 0:
        prev = _poly_table_d4(a0 - 1, a1, a2)
        lin = (1, 6, 8)
    elif a1 > 0:
        prev = _poly_table_d4(0, a1 - 1, a2)
        lin = (1, 1, -2)
    else:
        prev = _poly_table_d4(0, 0, a2 - 1)
        lin = (1, -3, 2)

    out: Dict[Tuple[int, int, int], int] = {}
    c0, c1, c2 = lin
    for (p0, p1, p2), v in prev.items():
        k0 = (p0 + 1, p1, p2)
        out[k0] = out.get(k0, 0) + v * c0
        k1 = (p0, p1 + 1, p2)
        out[k1] = out.get(k1, 0) + v * c1
        k2 = (p0, p1, p2 + 1)
        out[k2] = out.get(k2, 0) + v * c2
    return {k: val for k, val in out.items() if val != 0}


def alpha_d4_rational(
    i: int, j: int, t: int, p0: int, p1: int, p2: int, a1: int, a2: int, k: int, n: int
) -> Fraction:
    a = a1 + a2
    if t < a:
        return Fraction(0)
    b = beta_coeff(i - a, j - a, k - a, n - a, t - a)
    if b == 0:
        return Fraction(0)
    floc = _poly_table_d4(t - a, a1, a2).get((p0, p1, p2), 0)
    if floc == 0:
        return Fraction(0)
    exp15 = (i // 2) + (j // 2) - t
    f15 = Fraction(15 ** exp15, 1) if exp15 >= 0 else Fraction(1, 15 ** (-exp15))
    return Fraction(b * floc, 1) * f15


def gamma_d4(i: int, j: int, t: int, p0: int, p1: int, p2: int, n: int) -> int:
    c0 = n - i - j + t
    if c0 < 0 or i - t < 0 or j - t < 0 or p0 < 0 or p1 < 0 or p2 < 0:
        return 0
    mult = math.factorial(n) // (
        math.factorial(c0)
        * math.factorial(i - t)
        * math.factorial(j - t)
        * math.factorial(p0)
        * math.factorial(p1)
        * math.factorial(p2)
    )
    return mult * (15 ** (i + j - t)) * (6 ** p1) * (8 ** p2)


def _add_w3_blocks_d4(
    sdp: ExactBlockSDP,
    n: int,
    delta: int,
    get_var_from_c: Any,
) -> None:
    """
    Exact S_3^n wr S_n 3-copy Brauer SDP blocks w3_{m1}_{ms}_{mE}_{k} over pure Q,
    using positive diagonal congruence D_s = sqrt(binom(d, s)) (redteam #156/#158 fix).
    Caches powers and Sym^d(M_E) entry polynomials so large n builds swiftly.
    """
    M1_p = {
        (1, 0, 0, 0, 0, 0): (Fraction(15, 8), Fraction(0)),
        (0, 1, 0, 0, 0, 0): (Fraction(45, 8), Fraction(0)),
        (0, 0, 1, 0, 0, 0): (Fraction(45, 8), Fraction(0)),
        (0, 0, 0, 1, 0, 0): (Fraction(45, 8), Fraction(0)),
        (0, 0, 0, 0, 1, 0): (Fraction(90, 8), Fraction(0)),
    }
    Ms_p = {
        (1, 0, 0, 0, 0, 0): (Fraction(3, 8), Fraction(0)),
        (0, 1, 0, 0, 0, 0): (Fraction(-15, 8), Fraction(0)),
        (0, 0, 1, 0, 0, 0): (Fraction(-15, 8), Fraction(0)),
        (0, 0, 0, 1, 0, 0): (Fraction(-15, 8), Fraction(0)),
        (0, 0, 0, 0, 1, 0): (Fraction(90, 8), Fraction(0)),
    }
    a_p = {
        (1, 0, 0, 0, 0, 0): (Fraction(15, 16), Fraction(0)),
        (0, 1, 0, 0, 0, 0): (Fraction(-15, 16), Fraction(0)),
        (0, 0, 1, 0, 0, 0): (Fraction(-15, 16), Fraction(0)),
        (0, 0, 0, 1, 0, 0): (Fraction(-15, 16), Fraction(0)),
        (0, 0, 0, 0, 1, 0): (Fraction(-90, 16), Fraction(0)),
        (0, 0, 0, 0, 0, 1): (Fraction(-15, 2), Fraction(-15)),
    }
    d_p = {
        (1, 0, 0, 0, 0, 0): (Fraction(15, 16), Fraction(0)),
        (0, 1, 0, 0, 0, 0): (Fraction(-15, 16), Fraction(0)),
        (0, 0, 1, 0, 0, 0): (Fraction(-15, 16), Fraction(0)),
        (0, 0, 0, 1, 0, 0): (Fraction(-15, 16), Fraction(0)),
        (0, 0, 0, 0, 1, 0): (Fraction(-90, 16), Fraction(0)),
        (0, 0, 0, 0, 0, 1): (Fraction(15, 2), Fraction(15)),
    }
    b_p = {
        (0, 0, 0, 1, 0, 0): (Fraction(15, 4), Fraction(0)),
        (0, 1, 0, 0, 0, 0): (Fraction(0), Fraction(15, 4)),
        (0, 0, 1, 0, 0, 0): (Fraction(-15, 4), Fraction(-15, 4)),
    }
    c_p = {
        (0, 0, 0, 1, 0, 0): (Fraction(15, 4), Fraction(0)),
        (0, 1, 0, 0, 0, 0): (Fraction(-15, 4), Fraction(-15, 4)),
        (0, 0, 1, 0, 0, 0): (Fraction(0), Fraction(15, 4)),
    }

    ad = _poly_mul_qw(a_p, d_p)
    bc = _poly_mul_qw(b_p, c_p)
    det_p = dict(ad)
    for k_t, v_t in bc.items():
        nv = (-v_t[0], -v_t[1])
        det_p[k_t] = _qw_add(det_p[k_t], nv) if k_t in det_p else nv
    det_p = {k_t: v_t for k_t, v_t in det_p.items() if v_t != _Z_QW}

    M1_pows = _poly_pow_table_qw(M1_p, n, 6)
    Ms_pows = _poly_pow_table_qw(Ms_p, n, 6)
    det_pows = _poly_pow_table_qw(det_p, n // 2, 6)
    a_pows = _poly_pow_table_qw(a_p, n, 6)
    b_pows = _poly_pow_table_qw(b_p, n, 6)
    c_pows = _poly_pow_table_qw(c_p, n, 6)
    d_pows = _poly_pow_table_qw(d_p, n, 6)

    sym_entry_cache: Dict[Tuple[int, int, int], Dict[Tuple[int, ...], Tuple[Fraction, Fraction]]] = {}
    for d_sym in range(n + 1):
        for s in range(d_sym + 1):
            for r in range(s, d_sym + 1):
                entry_poly: Dict[Tuple[int, ...], Tuple[Fraction, Fraction]] = {}
                for p in range(max(0, r + s - d_sym), min(r, s) + 1):
                    mult = Fraction(
                        math.factorial(d_sym)
                        // (math.factorial(p) * math.factorial(s - p) * math.factorial(r - p) * math.factorial(d_sym - r - s + p))
                    )
                    term = _poly_mul_qw(a_pows[d_sym - r - s + p], b_pows[r - p])
                    term = _poly_mul_qw(term, c_pows[s - p])
                    term = _poly_mul_qw(term, d_pows[p])
                    for key, val in term.items():
                        sc = (mult * val[0], mult * val[1])
                        entry_poly[key] = _qw_add(entry_poly[key], sc) if key in entry_poly else sc
                sym_entry_cache[(d_sym, s, r)] = entry_poly

    # Initialize C++ d=4 var map once when libw3poly.dylib is available
    use_cpp_proj = False
    if _W3_LIB is not None and n <= 15:
        vm_keys: List[int] = []
        vm_vids: List[int] = []
        for c00 in range(n + 1):
            r1 = n - c00
            for c10 in range(r1 + 1):
                r2 = r1 - c10
                for c01 in range(r2 + 1):
                    r3 = r2 - c01
                    for ceq in range(r3 + 1):
                        r4 = r3 - ceq
                        for cp in range(r4 + 1):
                            cm = r4 - cp
                            if cm & 1:
                                continue
                            v_id = get_var_from_c(c00, c10, c01, ceq, cp, cm)
                            if v_id is not None:
                                pk = c00 | (c10 << 7) | (c01 << 14) | (ceq << 21) | (cp << 28) | (cm << 35)
                                vm_keys.append(pk)
                                vm_vids.append(v_id)
        if vm_keys:
            mk_arr = np.array(vm_keys, dtype=np.uint64)
            mv_arr = np.array(vm_vids, dtype=np.int32)
            _W3_LIB.w3_varmap_init(
                len(vm_keys),
                mk_arr.ctypes.data_as(_U64_P),
                mv_arr.ctypes.data_as(_I32_P),
                len(sdp.var_names),
            )
            use_cpp_proj = True

    sym_packed: Dict[Tuple[int, int, int], Any] = {}
    if use_cpp_proj:
        for k_sr, e_poly in sym_entry_cache.items():
            sym_packed[k_sr] = _pack_poly_to_arrays(e_poly)

    for m1 in range(n + 1):
        for ms in range(n - m1 + 1):
            mE = n - m1 - ms
            m1ms = _poly_mul_qw(M1_pows[m1], Ms_pows[ms])
            for k in range(mE // 2 + 1):
                d_sym = mE - 2 * k
                pref_poly = m1ms if k == 0 else _poly_mul_qw(m1ms, det_pows[k])
                pa_pref = _pack_poly_to_arrays(pref_poly) if use_cpp_proj else None
                blk = sdp.add_block(f"w3_{m1}_{ms}_{mE}_{k}", d_sym + 1)
                for s in range(d_sym + 1):
                    for r in range(s, d_sym + 1):
                        pb_sym = sym_packed.get((d_sym, s, r)) if use_cpp_proj else None
                        if (
                            use_cpp_proj
                            and pa_pref is not None
                            and pb_sym is not None
                            and pa_pref[3] is not None
                            and pb_sym[3] is not None
                            and (pa_pref[5].bit_length() + pb_sym[5].bit_length() + 24 <= 253)
                        ):
                            _, la, kA, a0t, a1t, _ = pa_pref
                            _, lb, kB, b0t, b1t, _ = pb_sym
                            nout = _W3_LIB.w3_poly_mul_project_d4_i256(
                                int(kA.shape[0]),
                                kA.ctypes.data_as(_U64_P),
                                a0t[0].ctypes.data_as(_U64_P), a0t[1].ctypes.data_as(_U64_P), a0t[2].ctypes.data_as(_U64_P), a0t[3].ctypes.data_as(_I64_P),
                                a1t[0].ctypes.data_as(_U64_P), a1t[1].ctypes.data_as(_U64_P), a1t[2].ctypes.data_as(_U64_P), a1t[3].ctypes.data_as(_I64_P),
                                int(kB.shape[0]),
                                kB.ctypes.data_as(_U64_P),
                                b0t[0].ctypes.data_as(_U64_P), b0t[1].ctypes.data_as(_U64_P), b0t[2].ctypes.data_as(_U64_P), b0t[3].ctypes.data_as(_I64_P),
                                b1t[0].ctypes.data_as(_U64_P), b1t[1].ctypes.data_as(_U64_P), b1t[2].ctypes.data_as(_U64_P), b1t[3].ctypes.data_as(_I64_P),
                            )
                            if nout:
                                D = la * lb
                                vo = np.empty(nout, dtype=np.int32)
                                rw0 = np.empty(nout, dtype=np.uint64); rw1 = np.empty(nout, dtype=np.uint64); rw2 = np.empty(nout, dtype=np.uint64); rw3 = np.empty(nout, dtype=np.int64)
                                iw0 = np.empty(nout, dtype=np.uint64); iw1 = np.empty(nout, dtype=np.uint64); iw2 = np.empty(nout, dtype=np.uint64); iw3 = np.empty(nout, dtype=np.int64)
                                _W3_LIB.w3_poly_project_copy_out_i256(
                                    vo.ctypes.data_as(_I32_P),
                                    rw0.ctypes.data_as(_U64_P), rw1.ctypes.data_as(_U64_P), rw2.ctypes.data_as(_U64_P), rw3.ctypes.data_as(_I64_P),
                                    iw0.ctypes.data_as(_U64_P), iw1.ctypes.data_as(_U64_P), iw2.ctypes.data_as(_U64_P), iw3.ctypes.data_as(_I64_P),
                                )
                                for v_id, a0, a1, a2, a3, b0, b1, b2, b3 in zip(
                                    vo.tolist(),
                                    rw0.tolist(), rw1.tolist(), rw2.tolist(), rw3.tolist(),
                                    iw0.tolist(), iw1.tolist(), iw2.tolist(), iw3.tolist(),
                                ):
                                    im_val = (b3 << 192) | (b2 << 128) | (b1 << 64) | b0
                                    if im_val != 0:
                                        raise RuntimeError(f"Non-rational w-part in W3_d4 ({m1},{ms},{mE},{k}) at ({s},{r}): {im_val}")
                                    re_val = (a3 << 192) | (a2 << 128) | (a1 << 64) | a0
                                    if re_val != 0:
                                        blk.add_var(v_id, s, r, Fraction(re_val, D))
                            continue

                        full_poly = _poly_mul_qw(pref_poly, sym_entry_cache[(d_sym, s, r)])
                        v_acc: Dict[int, Tuple[Fraction, Fraction]] = {}
                        for ct, coef in full_poly.items():
                            c00, c10, c01, ceq, cp, cm = ct
                            if cm & 1:
                                continue
                            v_id = get_var_from_c(c00, c10, c01, ceq, cp, cm)
                            if v_id is None:
                                continue
                            cur = v_acc.get(v_id)
                            v_acc[v_id] = coef if cur is None else _qw_add(cur, coef)
                        for v_id, (re_c, im_c) in v_acc.items():
                            if im_c != 0:
                                raise RuntimeError(f"Non-rational w-part in W3_d4 ({m1},{ms},{mE},{k}) at ({s},{r}): {im_c}")
                            if re_c != 0:
                                blk.add_var(v_id, s, r, re_c)


def build_d4_ame_sdp(
    n: int,
    include_complement: bool = True,
    include_signed_complement: bool = False,
    include_proj_all: bool = True,
    include_pt3: bool = True,
    include_w3: bool = False,
    include_shadow: bool = True,
) -> ExactBlockSDP:
    delta = (n // 2) + 1
    q = 16
    _, S_k = compute_pure_ame_weights(n, 4)
    sdp = ExactBlockSDP(
        f"AME({n},4)",
        {
            "n": n,
            "d": 4,
            "delta": delta,
            "symmetry_algebra": f"Sp(4,2)_wr_S{n}",
            "include_proj": include_proj_all,
            "include_pt3": include_pt3,
            "include_w3": include_w3,
        },
    )

    orbit_to_var: Dict[Tuple[int, int, Tuple[int, int, int]], int] = {}

    def get_var(i: int, j: int, t: int, p0: int, p1: int, p2: int) -> Optional[int]:
        if p2 & 1:
            return None
        k3 = i + j - t - p0
        if (0 < i < delta) or (0 < j < delta) or (0 < k3 < delta):
            return None
        w_sorted = tuple(sorted((i, j, k3)))
        key = (p1, p2, (w_sorted[0], w_sorted[1], w_sorted[2]))
        if key not in orbit_to_var:
            orbit_to_var[key] = sdp.add_var(
                f"x_p1_{p1}_p2_{p2}_{w_sorted[0]}_{w_sorted[1]}_{w_sorted[2]}"
            )
        return orbit_to_var[key]

    def get_var_c(c00: int, c10: int, c01: int, ceq: int, cp: int, cm: int) -> Optional[int]:
        if cm & 1:
            return None
        wi = c10 + ceq + cp + cm
        wj = c01 + ceq + cp + cm
        wk = c10 + c01 + cp + cm
        if (0 < wi < delta) or (0 < wj < delta) or (0 < wk < delta):
            return None
        w_sorted = tuple(sorted((wi, wj, wk)))
        key = (cp, cm, (w_sorted[0], w_sorted[1], w_sorted[2]))
        return orbit_to_var.get(key)

    for i in range(n + 1):
        for j in range(i, n + 1):
            for t in range(max(0, i + j - n), i + 1):
                for p0 in range(t + 1):
                    for p1 in range(t - p0 + 1):
                        p2 = t - p0 - p1
                        get_var(i, j, t, p0, p1, p2)

    v00 = get_var(0, 0, 0, 0, 0, 0)
    assert v00 is not None
    sdp.add_equality("norm_00", {v00: Fraction(1)}, Fraction(1))

    # Pure-state subsystem projector constraints (s in [delta..n], Eq. 184)
    s_proj = range(delta, n + 1) if include_proj_all else (n,)
    for s in s_proj:
        for i in [0] + list(range(delta, s + 1)):
            coeffs: Dict[int, Fraction] = {}
            for j in range(n + 1):
                for t in range(max(0, i + j - n), min(i, j) + 1):
                    c00 = n - i - j + t
                    if c00 < n - s:
                        continue
                    mult_c00 = binom(c00, n - s)
                    for p0 in range(t + 1):
                        for p1 in range(t - p0 + 1):
                            p2 = t - p0 - p1
                            v = get_var(i, j, t, p0, p1, p2)
                            if v is not None:
                                coeffs[v] = coeffs.get(v, Fraction(0)) + Fraction(
                                    mult_c00 * gamma_d4(i, j, t, p0, p1, p2, n)
                                )
            vi0 = get_var(i, 0, 0, 0, 0, 0)
            if vi0 is not None:
                coeffs[vi0] = coeffs.get(vi0, Fraction(0)) - Fraction(
                    binom(n - i, s - i) * (4 ** (2 * s - n)) * gamma_d4(i, 0, 0, 0, 0, 0, n)
                )
            if any(val != 0 for val in coeffs.values()):
                sdp.add_equality(f"proj_{s}_{i}", coeffs, Fraction(0))

    # Level-2.2: Exact Partial-Transpose Cube Identity (PT3, Eq. 192) for s = 1..n//2
    if include_pt3:
        # Group valid triples by (c_minus // 2, v_id) for fast multi-s evaluation
        # Since all valid variables have even cm, accumulate sum_{tuples with cm} gamma4(ct) per (cm, v_id)
        gamma_by_cm_v: Dict[int, Dict[int, int]] = {}
        for i in range(n + 1):
            for j in range(n + 1):
                for t in range(max(0, i + j - n), min(i, j) + 1):
                    for p0 in range(t + 1):
                        for p1 in range(t - p0 + 1):
                            p2 = t - p0 - p1
                            if p2 & 1:
                                continue
                            v = get_var(i, j, t, p0, p1, p2)
                            if v is not None:
                                d_cm = gamma_by_cm_v.setdefault(p2, {})
                                d_cm[v] = d_cm.get(v, 0) + gamma_d4(i, j, t, p0, p1, p2, n)

        for s in range(1, n // 2 + 1):
            pt_coeffs: Dict[int, Fraction] = {}
            for cm, vdict in gamma_by_cm_v.items():
                inner = 0
                for a_pt in range(max(0, cm - (n - s)), min(s, cm) + 1):
                    inner += parity_sign(cm - a_pt) * binom(s, a_pt) * binom(n - s, cm - a_pt)
                if inner == 0:
                    continue
                pref_cm = Fraction(inner, binom(n, cm))
                for v_id, gsum in vdict.items():
                    pt_coeffs[v_id] = pt_coeffs.get(v_id, Fraction(0)) + pref_cm * gsum
            if pt_coeffs:
                sdp.add_equality(f"pt3_{s}", pt_coeffs, Fraction(16 ** n, 4 ** (2 * s)))

    # MacWilliams B_j = A_j and Rains shadow pre-check
    M_sh = rains_shadow_coeffs(n, 4)
    has_neg_shadow = any(sk < 0 for sk in S_k)
    for j in range(n + 1):
        mw_coeffs: Dict[int, Fraction] = {}
        sh_coeffs: Dict[int, Fraction] = {}
        for i in range(n + 1):
            vi0 = get_var(i, 0, 0, 0, 0, 0)
            if vi0 is None:
                continue
            gi = gamma_d4(i, 0, 0, 0, 0, 0, n)
            kji = krawtchouk(j, i, n, q)
            mw_coeffs[vi0] = mw_coeffs.get(vi0, Fraction(0)) + Fraction(kji * gi, 4 ** n)
            sh_coeffs[vi0] = sh_coeffs.get(vi0, Fraction(0)) + M_sh[j][i] * gi
        vj0 = get_var(j, 0, 0, 0, 0, 0)
        if vj0 is not None:
            mw_coeffs[vj0] = mw_coeffs.get(vj0, Fraction(0)) - Fraction(gamma_d4(j, 0, 0, 0, 0, 0, n))
        if any(val != 0 for val in mw_coeffs.values()):
            sdp.add_equality(f"macwilliams_{j}", mw_coeffs, Fraction(0))
        if include_shadow and has_neg_shadow and any(val != 0 for val in sh_coeffs.values()):
            sdp.add_inequality(f"shadow_{j}", sh_coeffs, Fraction(0))

    # Sp(4, 2) wr S_n Terwilliger PSD blocks: primal_{n9}_{n5}_{k}, comp_{n9}_{n5}_{k}
    for n9 in range(n + 1):
        for n5 in range(n - n9 + 1):
            c_slots = n - n9 - n5
            for k in range(c_slots // 2 + 1):
                idx_all = list(range(k, c_slots - k + 1))
                act_p = [i0 for i0 in idx_all if i0 + n9 + n5 == 0 or i0 + n9 + n5 >= delta]
                act_c = [i0 for i0 in idx_all if not (n9 == 0 and n5 == 0 and k == 0 and i0 == 0)]

                def fill_block4(indices: List[int], mode: str, blk_name: str) -> None:
                    dim = len(indices)
                    if dim == 0:
                        return
                    blk = sdp.add_block(blk_name, dim)
                    blk.clean_diag = [Fraction(15 ** ((i0 + 1) // 2), 1) for i0 in indices]
                    for r_idx, i0 in enumerate(indices):
                        i = i0 + n9 + n5
                        for c_idx in range(r_idx, dim):
                            j0 = indices[c_idx]
                            j = j0 + n9 + n5
                            for t0 in range(max(0, i0 + j0 - c_slots), min(i0, j0) + 1):
                                b_val = beta_coeff(i0, j0, k, c_slots, t0)
                                if b_val == 0:
                                    continue
                                t = t0 + n9 + n5
                                exp15 = (i0 // 2) + (j0 // 2) - t0
                                f15 = Fraction(15 ** exp15, 1) if exp15 >= 0 else Fraction(1, 15 ** (-exp15))
                                bf = Fraction(b_val, 1) * f15
                                ptab = _poly_table_d4(t0, n9, n5)

                                acc: Dict[int, int] = {}
                                for (p0, p1, p2), floc in ptab.items():
                                    if p0 + p1 + p2 != t:
                                        continue
                                    v = get_var(i, j, t, p0, p1, p2)
                                    k3 = i + j - t - p0
                                    vk3 = get_var(k3, 0, 0, 0, 0, 0)
                                    if mode == "primal":
                                        if v is not None:
                                            acc[v] = acc.get(v, 0) + floc
                                    elif mode == "comp":
                                        if v is not None:
                                            acc[v] = acc.get(v, 0) - floc
                                        if vk3 is not None:
                                            acc[vk3] = acc.get(vk3, 0) + floc
                                    elif mode == "scomp":
                                        if v is not None:
                                            acc[v] = acc.get(v, 0) - floc
                                        if vk3 is not None:
                                            acc[vk3] = acc.get(vk3, 0) + parity_sign(p2) * floc
                                for v_id, iv in acc.items():
                                    if iv:
                                        blk.add_var(v_id, r_idx, c_idx, bf * iv)

                fill_block4(act_p, "primal", f"primal_{n9}_{n5}_{k}")
                if include_complement:
                    fill_block4(act_c, "comp", f"comp_{n9}_{n5}_{k}")
                if include_signed_complement:
                    fill_block4(act_c, "scomp", f"scomp_{n9}_{n5}_{k}")

    if include_w3:
        _add_w3_blocks_d4(sdp, n, delta, get_var_c)

    return sdp


# ============================================================================
# 3. QUTRITS (d = 3, Q = 9, SL(2, 3) wr S_n)
# ============================================================================

@functools.lru_cache(maxsize=None)
def _poly_table_d3(n3: int, np_: int, nm: int, t0: int) -> Dict[Tuple[int, int, int, int], Tuple[int, int]]:
    """
    Exact generating polynomial coefficients (re_int, im_s3_int) in Z + i*sqrt(3)*Z for SL(2, 3):
      (X0 + X1 + 3 X2 + 3 X3)^t0 * (X0 + X1 - X2 - X3)^n3
      * (X0 - X1 + i*s3 X2 - i*s3 X3)^np_ * (X0 - X1 - i*s3 X2 + i*s3 X3)^nm
    """
    if t0 == 0 and n3 == 0 and np_ == 0 and nm == 0:
        return {(0, 0, 0, 0): (1, 0)}

    def mul_z_is3(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] * v[0] - 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    if t0 > 0:
        prev = _poly_table_d3(n3, np_, nm, t0 - 1)
        lin = ((1, 0), (1, 0), (3, 0), (3, 0))
    elif n3 > 0:
        prev = _poly_table_d3(n3 - 1, np_, nm, 0)
        lin = ((1, 0), (1, 0), (-1, 0), (-1, 0))
    elif np_ > 0:
        prev = _poly_table_d3(0, np_ - 1, nm, 0)
        lin = ((1, 0), (-1, 0), (0, 1), (0, -1))
    else:
        prev = _poly_table_d3(0, 0, nm - 1, 0)
        lin = ((1, 0), (-1, 0), (0, -1), (0, 1))

    out: Dict[Tuple[int, int, int, int], Tuple[int, int]] = {}
    for (p0, p1, p2, p3), val in prev.items():
        for idx, nk in enumerate(
            ((p0 + 1, p1, p2, p3), (p0, p1 + 1, p2, p3), (p0, p1, p2 + 1, p3), (p0, p1, p2, p3 + 1))
        ):
            pr = mul_z_is3(val, lin[idx])
            cur = out.get(nk)
            if cur is None:
                out[nk] = pr
            else:
                out[nk] = (cur[0] + pr[0], cur[1] + pr[1])
    return {k: v for k, v in out.items() if v[0] != 0 or v[1] != 0}


def gamma_d3(i: int, j: int, t: int, p0: int, p1: int, p2: int, p3: int, n: int) -> int:
    c0 = n - i - j + t
    if c0 < 0 or i - t < 0 or j - t < 0 or p0 < 0 or p1 < 0 or p2 < 0 or p3 < 0:
        return 0
    mult = math.factorial(n) // (
        math.factorial(c0)
        * math.factorial(i - t)
        * math.factorial(j - t)
        * math.factorial(p0)
        * math.factorial(p1)
        * math.factorial(p2)
        * math.factorial(p3)
    )
    return mult * (8 ** (i + j - t)) * (3 ** (p2 + p3))


def canonical_d3_triple_key(
    i: int, j: int, k3: int, p1: int, p2: int, p3: int, global_conj_sym: bool = True
) -> Tuple[int, int, int, Tuple[int, int, int]]:
    """
    Canonicalizes (i, j, k3; p1, p2, p3):
      - If global_conj_sym=True (S_3 x (c_+ <-> c_-), Theorem 4.1(3)):
        r_c depends ONLY on (p1, min(p2, p3), max(p2, p3), sorted(i, j, k3)).
      - Otherwise (S_3 only): odd perms swap (p2, p3).
    """
    if global_conj_sym or i == j or j == k3 or i == k3:
        w_sorted = tuple(sorted((i, j, k3)))
        return (p1, min(p2, p3), max(p2, p3), (w_sorted[0], w_sorted[1], w_sorted[2]))
    arr = [i, j, k3]
    inv = 0
    for u in range(3):
        for v in range(u + 1, 3):
            if arr[u] > arr[v]:
                inv += 1
    w_sorted = tuple(sorted(arr))
    if (inv & 1) == 0:
        return (p1, p2, p3, (w_sorted[0], w_sorted[1], w_sorted[2]))
    return (p1, p3, p2, (w_sorted[0], w_sorted[1], w_sorted[2]))


def _add_w3_blocks_d3(
    sdp: ExactBlockSDP,
    n: int,
    delta: int,
    get_var_from_c: Any,
) -> None:
    """
    Exact S_3^n wr S_n 3-copy Brauer SDP blocks w3_{m1}_{ms}_{mE}_{k} over pure Q for d=3,
    with positive diagonal congruence D_s = sqrt(binom(d, s)) (#158 fix) AND exact global
    eta_{(c_+ - c_-) mod 3} phase multiplication after extracting [y^c] (fixing the period-6
    vs period-3 site-absorption bug in theory_qudit_sdp.md Eq. 208-211!).
    """
    M1_p = {
        (1, 0, 0, 0, 0, 0, 0): (Fraction(20, 9), Fraction(0)),
        (0, 1, 0, 0, 0, 0, 0): (Fraction(40, 9), Fraction(0)),
        (0, 0, 1, 0, 0, 0, 0): (Fraction(40, 9), Fraction(0)),
        (0, 0, 0, 1, 0, 0, 0): (Fraction(40, 9), Fraction(0)),
        (0, 0, 0, 0, 1, 0, 0): (Fraction(16, 9), Fraction(0)),
        (0, 0, 0, 0, 0, 1, 0): (Fraction(0), Fraction(-24, 9)),     # 24/9 * eta_1^{-1} = 24/9 * (-w)
        (0, 0, 0, 0, 0, 0, 1): (Fraction(24, 9), Fraction(24, 9)),    # 24/9 * eta_2^{-1} = 24/9 * (1+w)
    }
    Ms_p = {
        (1, 0, 0, 0, 0, 0, 0): (Fraction(2, 9), Fraction(0)),
        (0, 1, 0, 0, 0, 0, 0): (Fraction(-8, 9), Fraction(0)),
        (0, 0, 1, 0, 0, 0, 0): (Fraction(-8, 9), Fraction(0)),
        (0, 0, 0, 1, 0, 0, 0): (Fraction(-8, 9), Fraction(0)),
        (0, 0, 0, 0, 1, 0, 0): (Fraction(16, 9), Fraction(0)),
        (0, 0, 0, 0, 0, 1, 0): (Fraction(0), Fraction(-24, 9)),
        (0, 0, 0, 0, 0, 0, 1): (Fraction(24, 9), Fraction(24, 9)),
    }
    diag_base = {
        (1, 0, 0, 0, 0, 0, 0): (Fraction(8, 9), Fraction(0)),
        (0, 1, 0, 0, 0, 0, 0): (Fraction(-8, 9), Fraction(0)),
        (0, 0, 1, 0, 0, 0, 0): (Fraction(-8, 9), Fraction(0)),
        (0, 0, 0, 1, 0, 0, 0): (Fraction(-8, 9), Fraction(0)),
        (0, 0, 0, 0, 1, 0, 0): (Fraction(-8, 9), Fraction(0)),
    }
    a_p = dict(diag_base)
    a_p[(0, 0, 0, 0, 0, 1, 0)] = (Fraction(0), Fraction(-8, 3))
    a_p[(0, 0, 0, 0, 0, 0, 1)] = (Fraction(-16, 3), Fraction(-16, 3))
    d_p = dict(diag_base)
    d_p[(0, 0, 0, 0, 0, 1, 0)] = (Fraction(0), Fraction(16, 3))
    d_p[(0, 0, 0, 0, 0, 0, 1)] = (Fraction(8, 3), Fraction(8, 3))
    b_p = {
        (0, 1, 0, 0, 0, 0, 0): (Fraction(-8, 3), Fraction(-8, 3)),
        (0, 0, 1, 0, 0, 0, 0): (Fraction(8, 3), Fraction(0)),
        (0, 0, 0, 1, 0, 0, 0): (Fraction(0), Fraction(8, 3)),
    }
    c_p = {
        (0, 1, 0, 0, 0, 0, 0): (Fraction(0), Fraction(8, 3)),
        (0, 0, 1, 0, 0, 0, 0): (Fraction(8, 3), Fraction(0)),
        (0, 0, 0, 1, 0, 0, 0): (Fraction(-8, 3), Fraction(-8, 3)),
    }
    eta_qw = (
        (Fraction(1), Fraction(0)),
        (Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(-1)),
    )

    ad = _poly_mul_qw(a_p, d_p)
    bc = _poly_mul_qw(b_p, c_p)
    det_p = dict(ad)
    for k_t, v_t in bc.items():
        nv = (-v_t[0], -v_t[1])
        det_p[k_t] = _qw_add(det_p[k_t], nv) if k_t in det_p else nv
    det_p = {k_t: v_t for k_t, v_t in det_p.items() if v_t != _Z_QW}

    M1_pows = _poly_pow_table_qw(M1_p, n, 7)
    Ms_pows = _poly_pow_table_qw(Ms_p, n, 7)
    det_pows = _poly_pow_table_qw(det_p, n // 2, 7)
    a_pows = _poly_pow_table_qw(a_p, n, 7)
    b_pows = _poly_pow_table_qw(b_p, n, 7)
    c_pows = _poly_pow_table_qw(c_p, n, 7)
    d_pows = _poly_pow_table_qw(d_p, n, 7)

    sym_entry_cache: Dict[Tuple[int, int, int], Dict[Tuple[int, ...], Tuple[Fraction, Fraction]]] = {}
    for d_sym in range(n + 1):
        for s in range(d_sym + 1):
            for r in range(s, d_sym + 1):
                entry_poly: Dict[Tuple[int, ...], Tuple[Fraction, Fraction]] = {}
                for p in range(max(0, r + s - d_sym), min(r, s) + 1):
                    mult = Fraction(
                        math.factorial(d_sym)
                        // (math.factorial(p) * math.factorial(s - p) * math.factorial(r - p) * math.factorial(d_sym - r - s + p))
                    )
                    term = _poly_mul_qw(a_pows[d_sym - r - s + p], b_pows[r - p])
                    term = _poly_mul_qw(term, c_pows[s - p])
                    term = _poly_mul_qw(term, d_pows[p])
                    for key, val in term.items():
                        sc = (mult * val[0], mult * val[1])
                        entry_poly[key] = _qw_add(entry_poly[key], sc) if key in entry_poly else sc
                sym_entry_cache[(d_sym, s, r)] = entry_poly

    for m1 in range(n + 1):
        for ms in range(n - m1 + 1):
            mE = n - m1 - ms
            m1ms = _poly_mul_qw(M1_pows[m1], Ms_pows[ms])
            for k in range(mE // 2 + 1):
                d_sym = mE - 2 * k
                pref_poly = m1ms if k == 0 else _poly_mul_qw(m1ms, det_pows[k])
                blk = sdp.add_block(f"w3_{m1}_{ms}_{mE}_{k}", d_sym + 1)
                for s in range(d_sym + 1):
                    for r in range(s, d_sym + 1):
                        full_poly = _poly_mul_qw(pref_poly, sym_entry_cache[(d_sym, s, r)])
                        v_acc: Dict[int, Tuple[Fraction, Fraction]] = {}
                        for ct, coef in full_poly.items():
                            c00, c10, c01, ceq, copp, cp, cm = ct
                            v_id = get_var_from_c(c00, c10, c01, ceq, copp, cp, cm)
                            if v_id is None:
                                continue
                            coef_eta = _qw_mul(coef, eta_qw[(cp - cm) % 3])
                            cur = v_acc.get(v_id)
                            v_acc[v_id] = coef_eta if cur is None else _qw_add(cur, coef_eta)
                        for v_id, (re_c, im_c) in v_acc.items():
                            if im_c != 0:
                                raise RuntimeError(f"Non-rational w-part in W3_d3 ({m1},{ms},{mE},{k}) at ({s},{r}): {im_c}")
                            if re_c != 0:
                                blk.add_var(v_id, s, r, re_c)


def build_d3_ame_sdp(
    n: int,
    global_conj_sym: bool = True,
    include_complement: bool = True,
    include_cos_complement: bool = False,
    include_proj_all: bool = True,
    include_pt3: bool = True,
    include_w3: bool = False,
    include_shadow: bool = True,
) -> ExactBlockSDP:
    """
    Exact d = 3 SL(2,3) wr S_n SDP aligned with docs/theory_qudit_sdp.md §4-5:
      - Variable r_c in R with exact phase eta_{(c_+-c_-) mod 3} in {1, (1+i*s3)/2, (1-i*s3)/2}.
      - global_conj_sym=True applies S_3 x (c_+ <-> c_-) orbit compression and shrinks a2 == a3
        blocks from 2*dim to dim (pure Q real symmetric).
      - Pure-Q congruence (H_re, -3 H_im; 3 H_im, 3 H_re) on a2 > a3 Hermitian blocks.
    """
    delta = (n // 2) + 1
    q = 9
    _, S_k = compute_pure_ame_weights(n, 3)
    sdp = ExactBlockSDP(
        f"AME({n},3)",
        {
            "n": n,
            "d": 3,
            "delta": delta,
            "symmetry_algebra": f"SL(2,3)_wr_S{n}",
            "global_conj_sym": global_conj_sym,
            "include_proj": include_proj_all,
            "include_pt3": include_pt3,
            "include_w3": include_w3,
        },
    )

    orbit_to_var: Dict[Tuple[int, int, int, Tuple[int, int, int]], int] = {}

    def get_r_var(i: int, j: int, t: int, p0: int, p1: int, p2: int, p3: int) -> Optional[int]:
        k3 = i + j - t - p0
        if (0 < i < delta) or (0 < j < delta) or (0 < k3 < delta):
            return None
        key = canonical_d3_triple_key(i, j, k3, p1, p2, p3, global_conj_sym=global_conj_sym)
        if key not in orbit_to_var:
            orbit_to_var[key] = sdp.add_var(
                f"r_p1_{key[0]}_p2_{key[1]}_p3_{key[2]}_{key[3][0]}_{key[3][1]}_{key[3][2]}"
            )
        return orbit_to_var[key]

    def get_r_var_c(c00: int, c10: int, c01: int, ceq: int, copp: int, cp: int, cm: int) -> Optional[int]:
        wi = c10 + ceq + copp + cp + cm
        wj = c01 + ceq + copp + cp + cm
        wk = c10 + c01 + copp + cp + cm
        if (0 < wi < delta) or (0 < wj < delta) or (0 < wk < delta):
            return None
        key = canonical_d3_triple_key(wi, wj, wk, copp, cp, cm, global_conj_sym=global_conj_sym)
        return orbit_to_var.get(key)

    for i in range(n + 1):
        for j in range(i, n + 1):
            for t in range(max(0, i + j - n), i + 1):
                for p0 in range(t + 1):
                    for p1 in range(t - p0 + 1):
                        for p2 in range(t - p0 - p1 + 1):
                            p3 = t - p0 - p1 - p2
                            get_r_var(i, j, t, p0, p1, p2, p3)

    v00 = get_r_var(0, 0, 0, 0, 0, 0, 0)
    assert v00 is not None
    sdp.add_equality("norm_00", {v00: Fraction(1)}, Fraction(1))

    # Subsystem projector identities (s in [delta..n], Eq. 184):
    # Note eta_0 = 1, Re(eta_1) = Re(eta_2) = 1/2, Im(eta_1) = -Im(eta_2) = sqrt(3)/2!
    s_proj = range(delta, n + 1) if include_proj_all else (n,)
    for s in s_proj:
        for i in [0] + list(range(delta, s + 1)):
            re_coeffs: Dict[int, Fraction] = {}
            im_coeffs: Dict[int, Fraction] = {}
            need_im = (s == n) and (not global_conj_sym)
            for j in range(n + 1):
                for t in range(max(0, i + j - n), min(i, j) + 1):
                    c0 = n - i - j + t
                    if c0 < n - s:
                        continue
                    mult_c0 = binom(c0, n - s)
                    for p0 in range(t + 1):
                        for p1 in range(t - p0 + 1):
                            for p2 in range(t - p0 - p1 + 1):
                                p3 = t - p0 - p1 - p2
                                v = get_r_var(i, j, t, p0, p1, p2, p3)
                                if v is None:
                                    continue
                                g_cnt = Fraction(mult_c0 * gamma_d3(i, j, t, p0, p1, p2, p3, n), 1)
                                d_mod = (p2 - p3) % 3
                                if d_mod == 0:
                                    re_coeffs[v] = re_coeffs.get(v, Fraction(0)) + g_cnt
                                else:
                                    re_coeffs[v] = re_coeffs.get(v, Fraction(0)) + g_cnt * Fraction(1, 2)
                                    if need_im:
                                        sgn_im = 1 if d_mod == 1 else -1
                                        im_coeffs[v] = im_coeffs.get(v, Fraction(0)) + g_cnt * sgn_im
            vi0 = get_r_var(i, 0, 0, 0, 0, 0, 0)
            if vi0 is not None:
                rhs_c = Fraction(binom(n - i, s - i) * (3 ** (2 * s - n)) * gamma_d3(i, 0, 0, 0, 0, 0, 0, n), 1)
                re_coeffs[vi0] = re_coeffs.get(vi0, Fraction(0)) - rhs_c
            if any(val != 0 for val in re_coeffs.values()):
                sdp.add_equality(f"proj_{s}_{i}", re_coeffs, Fraction(0))
            if need_im and any(val != 0 for val in im_coeffs.values()):
                sdp.add_equality(f"proj_im_{s}_{i}", im_coeffs, Fraction(0))

    # Level-2.2: Exact Partial-Transpose Cube Identity (PT3, Eq. 194) for s = 1..n//2
    if include_pt3:
        # Collect sum gamma_d3(ct) indexed by (cp, cm, v_id)
        gamma_by_cpcm_v: Dict[Tuple[int, int], Dict[int, int]] = {}
        for i in range(n + 1):
            for j in range(n + 1):
                for t in range(max(0, i + j - n), min(i, j) + 1):
                    for p0 in range(t + 1):
                        for p1 in range(t - p0 + 1):
                            for p2 in range(t - p0 - p1 + 1):
                                p3 = t - p0 - p1 - p2
                                v = get_r_var(i, j, t, p0, p1, p2, p3)
                                if v is not None:
                                    dv = gamma_by_cpcm_v.setdefault((p2, p3), {})
                                    dv[v] = dv.get(v, 0) + gamma_d3(i, j, t, p0, p1, p2, p3, n)

        def q3_add(u: Tuple[Fraction, Fraction], v: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
            return (u[0] + v[0], u[1] + v[1])

        def q3_mul(u: Tuple[Fraction, Fraction], v: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
            return (u[0] * v[0] - 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

        w_pows = [
            (Fraction(1), Fraction(0)),
            (Fraction(-1, 2), Fraction(1, 2)),
            (Fraction(-1, 2), Fraction(-1, 2)),
        ]
        eta_q3 = [
            (Fraction(1), Fraction(0)),
            (Fraction(1, 2), Fraction(1, 2)),
            (Fraction(1, 2), Fraction(-1, 2)),
        ]
        fact_n = math.factorial(n)
        for s in range(1, n // 2 + 1):
            ns = n - s
            pA: Dict[Tuple[int, int], Tuple[Fraction, Fraction]] = {}
            for a1 in range(s + 1):
                for b1 in range(s - a1 + 1):
                    pA[(a1, b1)] = (Fraction(binom(s, a1) * binom(s - a1, b1), 1), Fraction(0))
            pB: Dict[Tuple[int, int], Tuple[Fraction, Fraction]] = {}
            for a2 in range(ns + 1):
                for b2 in range(ns - a2 + 1):
                    c_int = binom(ns, a2) * binom(ns - a2, b2)
                    wp = w_pows[(2 * a2 + b2) % 3]
                    pB[(a2, b2)] = (c_int * wp[0], c_int * wp[1])
            Q_ns: Dict[Tuple[int, int], Tuple[Fraction, Fraction]] = {}
            for (a1, b1), v1 in pA.items():
                for (a2, b2), v2 in pB.items():
                    key_q = (a1 + a2, b1 + b2)
                    prod = q3_mul(v1, v2)
                    Q_ns[key_q] = prod if key_q not in Q_ns else q3_add(Q_ns[key_q], prod)

            pt_coeffs: Dict[int, Fraction] = {}
            for (cp, cm), vdict in gamma_by_cpcm_v.items():
                qv = Q_ns.get((cp, cm))
                if qv is None:
                    continue
                re_prod = q3_mul(qv, eta_q3[(cp - cm) % 3])[0]
                if re_prod == 0:
                    continue
                mult_tr = fact_n // (math.factorial(cp) * math.factorial(cm) * math.factorial(n - cp - cm))
                pref = re_prod / Fraction(mult_tr, 1)
                for v_id, gsum in vdict.items():
                    pt_coeffs[v_id] = pt_coeffs.get(v_id, Fraction(0)) + pref * gsum
            if pt_coeffs:
                sdp.add_equality(f"pt3_{s}", pt_coeffs, Fraction(9 ** n, 3 ** (2 * s)))

    # MacWilliams B_j = A_j and Rains shadow pre-check
    M_sh = rains_shadow_coeffs(n, 3)
    has_neg_shadow = any(sk < 0 for sk in S_k)
    for j in range(n + 1):
        mw_coeffs: Dict[int, Fraction] = {}
        sh_coeffs: Dict[int, Fraction] = {}
        for i in range(n + 1):
            vi0 = get_r_var(i, 0, 0, 0, 0, 0, 0)
            if vi0 is None:
                continue
            gi = gamma_d3(i, 0, 0, 0, 0, 0, 0, n)
            kji = krawtchouk(j, i, n, q)
            mw_coeffs[vi0] = mw_coeffs.get(vi0, Fraction(0)) + Fraction(kji * gi, 3 ** n)
            sh_coeffs[vi0] = sh_coeffs.get(vi0, Fraction(0)) + M_sh[j][i] * gi
        vj0 = get_r_var(j, 0, 0, 0, 0, 0, 0)
        if vj0 is not None:
            mw_coeffs[vj0] = mw_coeffs.get(vj0, Fraction(0)) - Fraction(gamma_d3(j, 0, 0, 0, 0, 0, 0, n))
        if any(val != 0 for val in mw_coeffs.values()):
            sdp.add_equality(f"macwilliams_{j}", mw_coeffs, Fraction(0))
        if include_shadow and has_neg_shadow and any(val != 0 for val in sh_coeffs.values()):
            sdp.add_inequality(f"shadow_{j}", sh_coeffs, Fraction(0))

    # Helper: multiplies (re + i s3 im) by 2 * eta_{exp_m3}, returning exact ints (2*re, 2*im_s3)
    # eta_0 = 1, eta_1 = 1/2 + i s3/2, eta_2 = 1/2 - i s3/2
    def mul_2eta_int(ar: int, ai: int, exp_m3: int) -> Tuple[int, int]:
        e = exp_m3 % 3
        if e == 0:
            return (2 * ar, 2 * ai)
        if e == 1:
            # (ar + i s3 ai) * (1 + i s3) = (ar - 3 ai) + i s3 (ar + ai)
            return (ar - 3 * ai, ar + ai)
        # e == 2: (ar + i s3 ai) * (1 - i s3) = (ar + 3 ai) + i s3 (ai - ar)
        return (ar + 3 * ai, ai - ar)

    def add_hermitian_congruence_term(
        blk: Any, d_sub: int, r_idx: int, c_idx: int, var_idx: int,
        c_re: Fraction, c_im_s3: Fraction, is_real_block: bool
    ) -> None:
        if is_real_block:
            if c_re != 0:
                blk.add_var(var_idx, r_idx, c_idx, c_re)
            return
        if r_idx == c_idx:
            if c_re != 0:
                blk.add_var(var_idx, r_idx, r_idx, c_re)
                blk.add_var(var_idx, d_sub + r_idx, d_sub + r_idx, 3 * c_re)
            return
        if c_re != 0:
            blk.add_var(var_idx, r_idx, c_idx, c_re)
            blk.add_var(var_idx, d_sub + r_idx, d_sub + c_idx, 3 * c_re)
        if c_im_s3 != 0:
            blk.add_var(var_idx, r_idx, d_sub + c_idx, -3 * c_im_s3)
            blk.add_var(var_idx, c_idx, d_sub + r_idx, +3 * c_im_s3)

    # SL(2, 3) wr S_n Terwilliger PSD blocks indexed by (n3, np_, nm, k) with np_ >= nm
    # (Theorem 4.2 + #159/#160 exact complement block without eta on x^{(0)})
    for n3 in range(n + 1):
        for np_ in range(n - n3 + 1):
            for nm in range(np_ + 1):
                if n3 + np_ + nm > n:
                    continue
                c_slots = n - n3 - np_ - nm
                is_real_blk = global_conj_sym and (np_ == nm)
                for k in range(c_slots // 2 + 1):
                    idx_all = list(range(k, c_slots - k + 1))
                    act_p = [i0 for i0 in idx_all if i0 + n3 + np_ + nm == 0 or i0 + n3 + np_ + nm >= delta]
                    act_c = [i0 for i0 in idx_all if not (n3 == 0 and np_ == 0 and nm == 0 and k == 0 and i0 == 0)]

                    def fill_block3(indices: List[int], mode: str, blk_name: str) -> None:
                        d_sub = len(indices)
                        if d_sub == 0:
                            return
                        dim_out = d_sub if is_real_blk else 2 * d_sub
                        blk = sdp.add_block(blk_name, dim_out)
                        for r_idx, i0 in enumerate(indices):
                            i = i0 + n3 + np_ + nm
                            for c_idx in range(r_idx, d_sub):
                                j0 = indices[c_idx]
                                j = j0 + n3 + np_ + nm
                                for t0 in range(max(0, i0 + j0 - c_slots), min(i0, j0) + 1):
                                    b_val = beta_coeff(i0, j0, k, c_slots, t0)
                                    if b_val == 0:
                                        continue
                                    t = t0 + n3 + np_ + nm
                                    exp8 = (i0 // 2) + (j0 // 2) - t0
                                    f8 = Fraction(8 ** exp8, 1) if exp8 >= 0 else Fraction(1, 8 ** (-exp8))
                                    bf_half = Fraction(b_val, 2) * f8
                                    ptab = _poly_table_d3(n3, np_, nm, t0)

                                    acc_re: Dict[int, int] = {}
                                    acc_im: Dict[int, int] = {}
                                    for (p0, p1, p2, p3), (ar, ai) in ptab.items():
                                        if p0 + p1 + p2 + p3 != t:
                                            continue
                                        v = get_r_var(i, j, t, p0, p1, p2, p3)
                                        k3 = i + j - t - p0
                                        vk3 = get_r_var(k3, 0, 0, 0, 0, 0, 0)
                                        delta_symp = (p2 - p3) % 3
                                        if mode == "primal":
                                            if v is not None:
                                                zr, zi = mul_2eta_int(ar, ai, delta_symp)
                                                acc_re[v] = acc_re.get(v, 0) + zr
                                                if not is_real_blk:
                                                    acc_im[v] = acc_im.get(v, 0) + zi
                                        elif mode == "comp":
                                            if v is not None:
                                                zr, zi = mul_2eta_int(ar, ai, delta_symp)
                                                acc_re[v] = acc_re.get(v, 0) - zr
                                                if not is_real_blk:
                                                    acc_im[v] = acc_im.get(v, 0) - zi
                                            if vk3 is not None:
                                                acc_re[vk3] = acc_re.get(vk3, 0) + 2 * ar
                                                if not is_real_blk:
                                                    acc_im[vk3] = acc_im.get(vk3, 0) + 2 * ai
                                        elif mode == "coscomp":
                                            if v is not None:
                                                zr, zi = mul_2eta_int(ar, ai, delta_symp)
                                                acc_re[v] = acc_re.get(v, 0) - zr
                                                if not is_real_blk:
                                                    acc_im[v] = acc_im.get(v, 0) - zi
                                            if vk3 is not None:
                                                # Re(omega^Delta) = +1 if Delta==0, -1/2 if Delta!=0 -> multiply by 2: +2 or -1!
                                                c_mult = 2 if delta_symp == 0 else -1
                                                acc_re[vk3] = acc_re.get(vk3, 0) + c_mult * ar
                                                if not is_real_blk:
                                                    acc_im[vk3] = acc_im.get(vk3, 0) + c_mult * ai

                                    keys_v = set(acc_re.keys()) if is_real_blk else (set(acc_re.keys()) | set(acc_im.keys()))
                                    for v_id in keys_v:
                                        mr = acc_re.get(v_id, 0)
                                        mi = 0 if is_real_blk else acc_im.get(v_id, 0)
                                        if mr or mi:
                                            add_hermitian_congruence_term(
                                                blk, d_sub, r_idx, c_idx, v_id,
                                                bf_half * mr, bf_half * mi, is_real_blk
                                            )

                    fill_block3(act_p, "primal", f"primal_{n3}_{np_}_{nm}_{k}")
                    if include_complement:
                        fill_block3(act_c, "comp", f"comp_{n3}_{np_}_{nm}_{k}")
                    if include_cos_complement:
                        fill_block3(act_c, "coscomp", f"coscomp_{n3}_{np_}_{nm}_{k}")

    if include_w3:
        _add_w3_blocks_d3(sdp, n, delta, get_r_var_c)

    return sdp


def build_ame_sdp(n: int, d: int, **kwargs) -> ExactBlockSDP:
    if d == 2:
        kw2 = {k: v for k, v in kwargs.items() if k in {
            "include_complement", "include_signed_complement", "include_proj_all", "include_shadow"
        }}
        return build_d2_ame_sdp(n, **kw2)
    if d == 3:
        kw3 = {k: v for k, v in kwargs.items() if k in {
            "global_conj_sym", "include_complement", "include_cos_complement",
            "include_proj_all", "include_pt3", "include_w3", "include_shadow"
        }}
        return build_d3_ame_sdp(n, **kw3)
    if d == 4:
        kw4 = {k: v for k, v in kwargs.items() if k in {
            "include_complement", "include_signed_complement",
            "include_proj_all", "include_pt3", "include_w3", "include_shadow"
        }}
        return build_d4_ame_sdp(n, **kw4)
    raise ValueError(f"Unsupported local dimension d={d}; expected d in {{2, 3, 4}}")
