#!/usr/bin/env python3
"""Audit script reproducing the quantitative claims of the manuscript:
1. F_8 multiplication, inverse, trace, power labels, and trace Gram matrix.
2. Exact Burnside orbit counts (cyclic, unordered cyclic, dihedral, affine C_4).
3. Uniform random-matrix sensitivity table for n = 13..19 and toy scores.
4. Empirical 585-row C_4 analysis: 378 cut orbits -> 68 distinct pass vectors,
   pass-count range 424..584, 63,381 positive vs 7,872 negative covariances,
   and explicit negative pair A={0,1,2,3,4,5,6,8}, B={0,1,2,3,4,7,10,12}.
5. Binary block-lift rank checks and certificate inverse checks against
   certificates/ame_{15,17}_8_fq_graph.json.
6. Orbit decomposition of the 48 length-17 winners (12 without Frob, 4 with Frob).
"""

from collections import Counter
import functools
from itertools import combinations, product
import json
from math import comb, gcd, log10, prod
import operator
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
CERT_DIR = next(
    (p / "certificates" for p in (HERE.parent, HERE.parent.parent) if (p / "certificates").is_dir()),
    HERE.parent / "certificates",
)

# Powers of alpha = 2 in F_2[alpha] / (alpha^3 + alpha + 1)
POWERS = [1, 2, 4, 3, 6, 7, 5]
MUL = [
    [POWERS[(POWERS.index(a) + POWERS.index(b)) % 7] if a * b else 0 for b in range(8)]
    for a in range(8)
]


def trace_f8(u):
    # Tr(u) = u + u^2 + u^4
    u2 = MUL[u][u]
    u4 = MUL[u2][u2]
    return u ^ u2 ^ u4


def cuts(n, H, comp=False):
    seen = set()
    for A in combinations(range(n), n // 2):
        s = sum(1 << x for x in A)
        if s in seen:
            continue
        yield A
        for h in H:
            t = sum(1 << (x * h % n) for x in A)
            for _ in range(n):
                seen.add(t)
                if comp:
                    seen.add((1 << n) - 1 - t)
                t = (t >> 1) | ((t & 1) << (n - 1))


def prob(q, k, m):
    return prod(1 - q ** (i - m) for i in range(k))


def norm_str(a):
    inv = MUL[next(x for x in a if x)].index(1)
    return "".join(str(MUL[x][inv]) for x in a)


def winner_orbit(s, frob=True):
    out = set()
    for h in range(1, 9):
        a = [int(s[min(i * h % 17, -i * h % 17) - 1]) for i in range(1, 9)]
        for _ in range(3 if frob else 1):
            out.add(norm_str(a))
            a = [MUL[x][x] for x in a]
    return out


def ok_cut_17(A, g):
    piv = {}
    for i in A:
        a = [g[min((i - j) % 17, (j - i) % 17) - 1] for j in range(17) if j not in A]
        for j, x in enumerate(a):
            if not x:
                continue
            if j not in piv:
                inv = MUL[x].index(1)
                piv[j] = [MUL[inv][t] for t in a]
                break
            for l, y in enumerate(piv[j]):
                a[l] ^= MUL[x][y]
        else:
            return False
    return True


def main():
    # 1. F_8 table and trace Gram matrix
    print("=== 1. F_8 arithmetic and trace Gram matrix ===")
    assert POWERS == [1, 2, 4, 3, 6, 7, 5]
    for x in range(8):
        tr = trace_f8(x)
        assert tr == (x & 1), f"trace mismatch at {x}: {tr}"
        inv_str = str(MUL[x].index(1)) if x else "-"
        print(f"row {x}: {MUL[x]}  inv={inv_str}  tr={tr}")
    basis = [1, 2, 4]  # 1, alpha, alpha^2
    gram = [[trace_f8(MUL[r][s]) for s in basis] for r in basis]
    assert gram == [[1, 0, 0], [0, 0, 1], [0, 1, 0]], f"unexpected Gram {gram}"
    print(f"Trace Gram matrix: {gram} (det = 1 over F_2)")

    # 2. Burnside verification
    print("\n=== 2. Exact Burnside orbit counts ===")
    b_cyc_15 = comb(15, 7) // 15
    b_dih_15 = (comb(15, 7) + 15 * comb(7, 3)) // 30
    b_cyc_17 = comb(17, 8) // 17
    b_dih_17 = (comb(17, 8) + 17 * comb(8, 4)) // 34
    b_c4_17 = (comb(17, 8) + 17 * comb(8, 4) + 34 * comb(4, 2)) // 68
    assert (b_cyc_15, b_dih_15) == (429, 232)
    assert (b_cyc_17, b_dih_17, b_c4_17) == (1430, 750, 378)
    print(f"n=15: cyc={b_cyc_15}, dih={b_dih_15}")
    print(f"n=17: cyc={b_cyc_17}, dih={b_dih_17}, aff_C4={b_c4_17}")

    # 3. Sensitivity table n = 13..19
    print("\n=== 3. Uniform-matrix sensitivity table (q=8, n=13..19) ===")
    p88 = prob(8, 8, 8)
    p89 = prob(8, 8, 9)
    print(f"P_8(8,8) = {p88:.9f}, -log10 = {-log10(p88):.9f}, fail = {1-p88:.9f}")
    print(f"P_8(8,9) = {p89:.9f}, -log10 = {-log10(p89):.9f}, fail = {1-p89:.9f}")
    print(f"fail ratio = {(1-p88)/(1-p89):.4f}x, -log10 ratio = {(-log10(p88))/(-log10(p89)):.4f}x")
    expected_orbits = {
        13: (132, 132, 76),
        14: (246, 128, 85),
        15: (429, 429, 232),
        16: (810, 415, 257),
        17: (1430, 1430, 750),
        18: (2704, 1367, 765),
        19: (4862, 4862, 2494),
    }
    for n in range(13, 20):
        k = n // 2
        P = prob(8, k, n - k)
        counts = tuple(
            len(list(cuts(n, H, b)))
            for H, b in [([1], False), ([1], n % 2 == 0), ([1, -1], n % 2 == 0)]
        )
        assert counts == expected_orbits[n], f"n={n}: got {counts}, want {expected_orbits[n]}"
        scores = [(c, round(k * log10(8) + c * log10(P), 6)) for c in counts]
        print(f"n={n}: P={P:.12f}, -log10P={-log10(P):.12f}, {scores}")

    print("\nToy scores for C_4 (M=378):")
    for N in (4096, 4095, 585):
        E = N * prob(8, 8, 9) ** 378
        ratio = (48 if N == 585 else 336) / E
        print(f"  N={N}: log10(E)={log10(E):.6f}, E={E:.6f}, ratio={ratio:.4f}x")
    e15 = 8**7 * prob(8, 7, 8) ** 429
    print(f"  n=15 raw cyc E = {e15:.6f} (normalized {e15/7:.6f})")
    print(f"  q=4, n=13 cyc score = {6*log10(4) + 132*log10(prob(4,6,7)):.6f}")

    # 4. Certificates and binary block-lift check
    print("\n=== 4. Certificates and binary block-lift verification ===")
    for n in (15, 17):
        k = n // 2
        cert_path = CERT_DIR / f"ame_{n}_8_fq_graph.json"
        d = json.loads(cert_path.read_text())
        G = d["full_gamma"]
        seen = set()
        for o in d["cut_orbits"]:
            A, S, V = o["A"], o["S"], o["V"]
            assert set(S).isdisjoint(A) and len(set(S)) == len(set(A)) == k
            for b in range(n):
                seen.add(tuple(sorted((i + b) % n for i in A)))
            for i, j in product(range(k), repeat=2):
                val = functools.reduce(
                    operator.xor, (MUL[V[i][l]][G[S[l]][A[j]]] for l in range(k))
                )
                assert val == (1 if i == j else 0)
        assert len(seen) == comb(n, k)
        # Binary block lift using basis {1, alpha, alpha^2} = (1, 2, 4)
        B = [
            [
                sum(
                    (trace_f8(MUL[MUL[G[i][j]][r]][s])) << (3 * j + t)
                    for j in range(n)
                    for t, s in enumerate((1, 2, 4))
                )
                for r in (1, 2, 4)
            ]
            for i in range(n)
        ]
        for A in seen:
            mask = sum(7 << (3 * i) for i in A)
            piv = {}
            for i in A:
                for x in B[i]:
                    x &= ~mask
                    while x and x.bit_length() in piv:
                        x ^= piv[x.bit_length()]
                    assert x != 0
                    piv[x.bit_length()] = x
            assert len(piv) == 3 * k
        print(f"n={n}: {len(seen)} cuts, {len(d['cut_orbits'])} JSON orbits, binary rank={3*k} OK")

    # 5. Empirical 585-row C_4 check and pairwise covariances
    print("\n=== 5. Empirical 585-row C_4 cut-pattern dependence ===")
    C = list(cuts(17, [1, -1, 4, -4]))
    assert len(C) == 378
    rows = [
        (a, b, c, a, c, d, d, b)
        for a, b, c, d in product(range(8), repeat=4)
        if next((x for x in (a, b, c, d) if x), 0) == 1
    ]
    assert len(rows) == 585
    masks = [sum(1 << i for i, g in enumerate(rows) if ok_cut_17(A, g)) for A in C]
    hits = {"".join(map(str, r)) for i, r in enumerate(rows) if all((x >> i) & 1 for x in masks)}
    assert len(hits) == 48
    assert all(
        s[0] == s[3] and s[1] == s[7] and s[2] == s[4] and s[5] == s[6] and winner_orbit(s) <= hits
        for s in hits
    )
    no_frob = Counter(min(winner_orbit(s, frob=False)) for s in hits)
    with_frob = Counter(min(winner_orbit(s, frob=True)) for s in hits)
    assert len(no_frob) == 12 and all(v == 4 for v in no_frob.values())
    assert dict(with_frob) == {
        "12212552": 12,
        "12212662": 12,
        "12313662": 12,
        "12616332": 12,
    }
    assert min(winner_orbit("12515222", frob=True)) == "12212662"
    print(f"Length-17 winners: {len(hits)} projective ({7*len(hits)} raw)")
    print(f"  Without Frobenius: {len(no_frob)} orbits of size 4")
    print(f"  With Frobenius:    {dict(sorted(with_frob.items()))}")

    ct = lambda x: bin(x).count("1")
    distinct_masks = len(set(masks))
    min_ct, max_ct = min(map(ct, masks)), max(map(ct, masks))
    indep_prod = prod(ct(x) / 585 for x in masks)
    assert (len(C), distinct_masks, min_ct, max_ct) == (378, 68, 424, 584)
    signs = Counter(
        (a > 0) - (a < 0)
        for x, y in combinations(masks, 2)
        for a in [585 * ct(x & y) - ct(x) * ct(y)]
    )
    assert signs[1] == 63381 and signs[-1] == 7872 and signs[0] == 0
    neg_pair = None
    for i, j in combinations(range(len(C)), 2):
        x, y = masks[i], masks[j]
        if 585 * ct(x & y) < ct(x) * ct(y):
            neg_pair = (C[i], C[j], ct(x), ct(y), ct(x & y))
            break
    assert neg_pair == ((0, 1, 2, 3, 4, 5, 6, 8), (0, 1, 2, 3, 4, 7, 10, 12), 568, 544, 528)
    print(f"Cut orbits={len(C)}, distinct pass vectors={distinct_masks}, range=[{min_ct}, {max_ct}]")
    print(f"Product of empirical marginals = {indep_prod:.4e}")
    print(f"Pairwise covariances: pos={signs[1]}, neg={signs[-1]}, zero={signs[0]}")
    print(f"First negative pair: A={neg_pair[0]}, B={neg_pair[1]}, |A|={neg_pair[2]}, |B|={neg_pair[3]}, |A&B|={neg_pair[4]}")

    # Write winner list for run_all.sh diff check against enumerate_all17.cpp
    out_hits = HERE / "expected_all17.txt"
    out_hits.write_text("\n".join(sorted(hits)) + "\n")
    print(f"Wrote {out_hits}")


if __name__ == "__main__":
    main()
