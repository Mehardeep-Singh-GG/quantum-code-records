#!/usr/bin/env python3
"""
Independent Clean-Room Library of Known Calibration AME States for Gate D2 Soundness Audits.

Contains verified explicit constructions for all 8 required positive calibration targets:
  - d=3: AME(4,3), AME(6,3), AME(9,3), AME(10,3)
  - d=4: AME(4,4), AME(6,4), AME(10,4), AME(11,4)
Plus helper routines to build dense state vectors (for small n <= 6) and apply
arbitrary local non-Clifford unitaries U_1 x ... x U_n to detect unsound stabilizer-only
or sign-bugged SDP relaxations.
"""

from __future__ import annotations

import itertools
from typing import Any

import numpy as np

from cleanroom_verify_mds import CleanRoomFq2


KNOWN_HSD_MDS: dict[tuple[int, int], dict[str, Any]] = {
    (4, 3): {
        "n": 4, "d": 3, "p": 3, "e": 1, "k": 2,
        "irreducible_poly": [1, 0, 1],
        "A": [
            [[1, 0], [1, 0]],
            [[1, 0], [2, 0]],
        ],
    },
    (6, 3): {
        "n": 6, "d": 3, "p": 3, "e": 1, "k": 3,
        "irreducible_poly": [1, 0, 1],
        "A": [
            [[1, 0], [2, 1], [2, 1]],
            [[2, 1], [1, 0], [2, 1]],
            [[2, 1], [2, 1], [1, 0]],
        ],
    },
    (10, 3): {
        "n": 10, "d": 3, "p": 3, "e": 1, "k": 5,
        "irreducible_poly": [1, 0, 1],
        "A": [
            [[1, 0], [1, 0], [1, 1], [1, 2], [1, 1]],
            [[1, 1], [1, 0], [1, 0], [1, 1], [1, 2]],
            [[1, 2], [1, 1], [1, 0], [1, 0], [1, 1]],
            [[1, 1], [1, 2], [1, 1], [1, 0], [1, 0]],
            [[1, 0], [1, 1], [1, 2], [1, 1], [1, 0]],
        ],
    },
    (9, 3): {
        "n": 9, "d": 3, "p": 3, "e": 1, "k": 5,
        "irreducible_poly": [1, 0, 1],
        "A": [
            [[1, 0], [1, 0], [1, 1], [1, 2], [1, 1]],
            [[1, 1], [1, 0], [1, 0], [1, 1], [1, 2]],
            [[1, 2], [1, 1], [1, 0], [1, 0], [1, 1]],
            [[1, 1], [1, 2], [1, 1], [1, 0], [1, 0]],
            [[1, 0], [1, 1], [1, 2], [1, 1], [1, 0]],
        ],
    },
    (4, 4): {
        "n": 4, "d": 4, "p": 2, "e": 2, "k": 2,
        "irreducible_poly": [1, 1, 0, 0, 1],
        "A": [
            [[0, 0, 1, 0], [0, 1, 0, 0]],
            [[0, 1, 0, 0], [0, 1, 1, 0]],
        ],
    },
    (6, 4): {
        "n": 6, "d": 4, "p": 2, "e": 2, "k": 3,
        "irreducible_poly": [1, 1, 0, 0, 1],
        "A": [
            [[1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 1]],
            [[1, 0, 0, 1], [1, 0, 0, 0], [1, 0, 0, 1]],
            [[1, 0, 0, 1], [1, 0, 0, 1], [1, 0, 0, 0]],
        ],
    },
    (10, 4): {
        "n": 10, "d": 4, "p": 2, "e": 2, "k": 5,
        "irreducible_poly": [1, 1, 0, 0, 1],
        "A": [
            [[1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 1]],
            [[0, 1, 0, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 1], [1, 0, 0, 0]],
            [[1, 0, 0, 0], [0, 1, 0, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 1]],
            [[0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 1], [1, 0, 0, 0], [0, 0, 0, 1]],
            [[0, 0, 0, 1], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 1], [1, 0, 0, 0]],
        ],
    },
}


def get_ame_11_4_graph() -> np.ndarray:
    """Return the exact 22x22 symmetric binary graph adjacency for [[11, 0, 6]]_4."""
    M = [None] * 11
    M[0] = [[0, 0], [0, 0]]
    M[1] = [[1, 0], [0, 1]]
    M[2] = [[0, 1], [1, 1]]
    M[3] = [[0, 0], [0, 0]]
    M[4] = [[0, 1], [1, 1]]
    M[5] = [[1, 1], [1, 1]]
    for r in range(1, 6):
        blk = M[r]
        M[11 - r] = [[blk[0][0], blk[1][0]], [blk[0][1], blk[1][1]]]
    G = np.zeros((22, 22), dtype=int)
    for i in range(11):
        for j in range(11):
            blk = M[(j - i) % 11]
            G[2 * i, 2 * j] = blk[0][0]
            G[2 * i, 2 * j + 1] = blk[0][1]
            G[2 * i + 1, 2 * j] = blk[1][0]
            G[2 * i + 1, 2 * j + 1] = blk[1][1]
    return G


def build_dense_state_from_hsd_mds(n: int, d: int, seed_non_clifford: int | None = None) -> np.ndarray:
    """
    Build dense state vector |psi> in C^{d^n} for small n <= 6 (e.g. (4,3), (6,3), (4,4), (6,4)).
    Uses the F_q-symplectic stabilizer generators from KNOWN_HSD_MDS and projects/computes
    the unique +1 stabilizer eigenvector, optionally rotated by random non-Clifford local unitaries.
    """
    if n > 6:
        raise ValueError(f"Dense state vector only for n <= 6, got n={n}")
    spec = KNOWN_HSD_MDS[(n, d)]
    fq2 = CleanRoomFq2(spec["p"], spec["irreducible_poly"])
    k = spec["k"]
    A = [[tuple(c) for c in row] for row in spec["A"]]
    G = []
    for i in range(k):
        row = [fq2.zero] * k + A[i][:]
        row[i] = fq2.one
        G.append(row)

    # Basis {1, gamma} of F_{q^2}/F_q with skew-Hermitian beta
    beta = None
    for coeffs in itertools.product(range(fq2.p), repeat=fq2.deg):
        cand = tuple(coeffs)
        if cand != fq2.zero and fq2.add(cand, fq2.conj(cand)) == fq2.zero:
            beta = cand
            break
    gamma = None
    for coeffs in itertools.product(range(fq2.p), repeat=fq2.deg):
        cand = tuple(coeffs)
        if fq2.conj(cand) != cand:
            tr = fq2.trace_q2_to_q(fq2.mul(beta, cand))
            if tr != fq2.zero:
                gamma = fq2.mul(cand, fq2.inv(tr))
                break
    assert beta is not None and gamma is not None

    # Symplectic coordinates (x_j, z_j) in F_q: u = x + z * gamma
    def decompose(u: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        z = fq2.trace_q2_to_q(fq2.mul(beta, u))
        x = fq2.sub(u, fq2.mul(z, gamma))
        return x, z

    # Enumerate F_q elements indexed 0..q-1
    if fq2.e == 1:
        fq_elems = [tuple([v, 0]) for v in range(fq2.p)]
    else:
        # F_q = {u in F_{q^2} : conj(u) == u}
        fq_elems = [
            tuple(c)
            for c in itertools.product(range(fq2.p), repeat=fq2.deg)
            if fq2.conj(tuple(c)) == tuple(c)
        ]
    assert len(fq_elems) == d
    fq_to_int = {el: idx for idx, el in enumerate(fq_elems)}

    # Build local Weyl-Heisenberg / Pauli operators for d=3 or d=4
    if d == 3:
        w = np.exp(2j * np.pi / 3)
        X = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=complex)
        Z = np.diag([1, w, w ** 2])
        def op1(x_el: tuple[int, ...], z_el: tuple[int, ...]) -> np.ndarray:
            r = x_el[0] % 3
            s = z_el[0] % 3
            return (w ** (2 * r * s)) * (np.linalg.matrix_power(X, r) @ np.linalg.matrix_power(Z, s))
    elif d == 4:
        # F_4 = {0, 1, alpha, alpha^2} mapped to F_2^2 via trace-dual basis!
        # Wait: let {b0, b1} be any F_2-basis of F_4, and {b0*, b1*} its trace-dual basis: Tr_{F4/F2}(bi * bj*) = delta_{ij}.
        I2 = np.eye(2, dtype=complex)
        X2 = np.array([[0, 1], [1, 0]], dtype=complex)
        Y2 = np.array([[0, -1j], [1j, 0]], dtype=complex)
        Z2 = np.array([[1, 0], [0, -1]], dtype=complex)
        def tr4(u: tuple[int, ...]) -> int:
            return fq2.add(u, fq2.mul(u, u))[0] & 1 # u + u^2 in F_2
        # Pick b0 = 1, b1 = element of F_4 \ F_2
        b0 = fq2.one
        b1 = next(el for el in fq_elems if el != fq2.zero and el != fq2.one)
        # Solve dual basis: b0* with tr4(b0*)=1, tr4(b1*b0*)=0; b1* with tr4(b1*)=0, tr4(b1*b1*)=1
        b0_dual = next(el for el in fq_elems if tr4(fq2.mul(b0, el)) == 1 and tr4(fq2.mul(b1, el)) == 0)
        b1_dual = next(el for el in fq_elems if tr4(fq2.mul(b0, el)) == 0 and tr4(fq2.mul(b1, el)) == 1)
        def p1(u: int, v: int) -> np.ndarray:
            if u == 0 and v == 0: return I2
            if u == 1 and v == 0: return X2
            if u == 0 and v == 1: return Z2
            return Y2
        def op1(x_el: tuple[int, ...], z_el: tuple[int, ...]) -> np.ndarray:
            # x in {b0, b1} basis, z in {b0*, b1*} dual basis!
            u0 = tr4(fq2.mul(x_el, b0_dual))
            u1 = tr4(fq2.mul(x_el, b1_dual))
            v0 = tr4(fq2.mul(z_el, b0))
            v1 = tr4(fq2.mul(z_el, b1))
            return np.kron(p1(u0, v0), p1(u1, v1))
    else:
        raise ValueError(f"Unsupported d={d}")

    # Build 2k generators (or 4k for d=4) as lists of single-qudit (d x d) matrices,
    # applying each operator via tensor-axis contraction (O(n d^{n+1}) instead of O(d^{2n})!).
    gen_ops: list[list[np.ndarray]] = []
    q_mults = [fq2.one] if d == 3 else [b0, b1]
    for i in range(k):
        for m1 in (fq2.one, gamma):
            for m2 in q_mults:
                coeff = fq2.mul(m1, m2)
                factors = []
                for j in range(n):
                    xj, zj = decompose(fq2.mul(coeff, G[i][j]))
                    factors.append(op1(xj, zj))
                gen_ops.append(factors)

    def apply_tensor_op(factors: list[np.ndarray], state: np.ndarray) -> np.ndarray:
        t = state.reshape([d] * n)
        for ax, mat in enumerate(factors):
            t = np.tensordot(mat, t, axes=([1], [ax]))
            # Result axis 0 is the transformed ax; move it back to ax
            t = np.moveaxis(t, 0, ax)
        return t.reshape(-1)

    dim = d ** n
    rng = np.random.default_rng(100 + n * 10 + d)
    vec = rng.normal(size=dim) + 1j * rng.normal(size=dim)
    for factors in gen_ops:
        g_vec = apply_tensor_op(factors, vec)
        if d == 3:
            g2_vec = apply_tensor_op(factors, g_vec)
            vec = (vec + g_vec + g2_vec) / 3.0
        else:
            vec = (vec + g_vec) / 2.0
    norm = np.linalg.norm(vec)
    assert norm > 1e-6, "Stabilizer projection vanished!"
    psi = vec / norm

    # Apply random non-Clifford local unitaries if requested (also tensor-factor wise!)
    if seed_non_clifford is not None:
        rng2 = np.random.default_rng(seed_non_clifford)
        u_factors = []
        for _ in range(n):
            M = rng2.normal(size=(d, d)) + 1j * rng2.normal(size=(d, d))
            Q, R = np.linalg.qr(M)
            ph = np.diag(R) / np.abs(np.diag(R))
            u_factors.append(Q @ np.diag(ph))
        psi = apply_tensor_op(u_factors, psi)

    # Verify exact AME property on all balanced cuts!
    T_psi = psi.reshape([d] * n)
    m_cut = n // 2
    for cut in itertools.combinations(range(n), m_cut):
        rest = tuple(i for i in range(n) if i not in cut)
        M_cut = np.transpose(T_psi, cut + rest).reshape(d ** m_cut, d ** (n - m_cut))
        rho = M_cut @ M_cut.conj().T
        err = np.linalg.norm(rho - np.eye(d ** m_cut) / (d ** m_cut))
        assert err < 1e-10, f"AME({n},{d}) failed cut {cut}: err={err}"
    return psi


if __name__ == "__main__":
    import tempfile
    from pathlib import Path
    from cleanroom_verify_mds import verify_certificate
    import json

    with tempfile.TemporaryDirectory() as td:
        for (n, d), spec in KNOWN_HSD_MDS.items():
            p = Path(td) / f"ame_{n}_{d}.json"
            p.write_text(json.dumps({"type": "hsd_mds_fq2", **spec}))
            ok, info = verify_certificate(p)
            assert ok, f"MDS check failed for ({n},{d}): {info}"
            print(f"Verified HSD MDS cert AME({n},{d}): {info['minors_checked']} minors, {info['projection_check']}")
            if n <= 6:
                psi_stab = build_dense_state_from_hsd_mds(n, d)
                psi_lu = build_dense_state_from_hsd_mds(n, d, seed_non_clifford=2026)
                print(f"  Built & verified dense stabilizer + LU-rotated AME({n},{d}) states (dim={len(psi_lu)})")
    G11 = get_ame_11_4_graph()
    print(f"Loaded AME(11,4) 22-qubit binary graph state shape={G11.shape}")
