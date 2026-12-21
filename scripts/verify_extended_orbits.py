#!/usr/bin/env python3
"""
Standalone verification of the Fourier splitting, shift-inversion symmetry,
12-component partition on all 585 normalized C_4 quadruples, universal char-2
obstructions (lambda_+- in F_8 and u in F_2), and explicit cut + nonzero kernel
vector certificates for all 11 failing components plus the winning path from
(1,2,2,5) to (1,2,5,2).
"""
from collections import Counter, deque
from itertools import combinations, product
import pathlib

N, K = 17, 8
SCRIPT_DIR = pathlib.Path(__file__).resolve().parent

def f8_mul(a, b):
    r = 0
    for _ in range(3):
        if b & 1:
            r ^= a
        a = (a << 1) ^ (0b1011 if a & 4 else 0)
        b >>= 1
    return r

M = [[f8_mul(a, b) for b in range(8)] for a in range(8)]
INV = [0] + [next(x for x in range(1, 8) if M[a][x] == 1) for a in range(1, 8)]
SQ = [M[a][a] for a in range(8)]

def f64_inv(u):
    nrm = SQ[u[0]] ^ M[u[0]][u[1]] ^ SQ[u[1]]
    assert nrm != 0
    inrm = INV[nrm]
    c = (u[0] ^ u[1], u[1])
    return (M[c[0]][inrm], M[c[1]][inrm])

def abcd_to_lambda(q):
    a, b, c, d = q
    return ((b ^ c ^ d, a ^ b), (d ^ a ^ b, c ^ d))

def lambda_to_abcd(lp, lm):
    b = lp[0] ^ lm[1]
    a = b ^ lp[1]
    d = lm[0] ^ lp[1]
    c = d ^ lm[1]
    return (a, b, c, d)

def norm(q):
    inv = INV[next(x for x in q if x)]
    return tuple(M[x][inv] for x in q)

def row(q):
    a, b, c, d = q
    return (a, b, c, a, c, d, d, b)

def build_gamma(q):
    r = (0,) + row(q) + row(q)[::-1]
    return [[r[(j - i) % N] for j in range(N)] for i in range(N)]

def mat_inv(A):
    n = len(A)
    aug = [A[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if aug[r][c]), None)
        if piv is None:
            return None
        aug[c], aug[piv] = aug[piv], aug[c]
        s = INV[aug[c][c]]
        aug[c] = [M[x][s] for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c]:
                f = aug[r][c]
                aug[r] = [aug[r][j] ^ M[f][aug[c][j]] for j in range(2 * n)]
    return [r[n:] for r in aug]

def phi_s(q, s):
    G = build_gamma(q)
    for i in range(N):
        G[i][i] = s
    Minv = mat_inv(G)
    if Minv is None:
        return None
    sinv = INV[s]
    assert all(Minv[i][i] == sinv for i in range(N))
    for i in range(N):
        Minv[i][i] = 0
    y = tuple(Minv[0][j] for j in (1, 2, 3, 6))
    assert build_gamma(y) == Minv
    return y

def psi_s(q, s):
    y = phi_s(q, s)
    if y is None:
        return None
    s2 = SQ[s]
    return tuple(M[s2][x] for x in y)

def act_h3(q):
    a, b, c, d = q
    return (c, d, b, a)

def act_h2(q):
    a, b, c, d = q
    return (b, a, d, c)

def act_frob(q):
    return tuple(SQ[x] for x in q)

def act_scale(q, c):
    return tuple(M[c][x] for x in q)

def left_kernel_vec(sub, m):
    r = len(sub)
    aug = [sub[i][:] + [1 if i == j else 0 for j in range(r)] for i in range(r)]
    piv = 0
    for c in range(m):
        found = next((i for i in range(piv, r) if aug[i][c]), None)
        if found is None:
            continue
        aug[piv], aug[found] = aug[found], aug[piv]
        s = INV[aug[piv][c]]
        aug[piv] = [M[x][s] for x in aug[piv]]
        for i in range(r):
            if i != piv and aug[i][c]:
                f = aug[i][c]
                aug[i] = [aug[i][j] ^ M[f][aug[piv][j]] for j in range(m + r)]
        piv += 1
    if piv == r:
        return None
    u = aug[piv][m:]
    assert any(u)
    return u

def verify_witness(q, A):
    G = build_gamma(q)
    Ac = [j for j in range(N) if j not in A]
    u = left_kernel_vec([[G[i][j] for j in Ac] for i in A], len(Ac))
    assert u is not None
    w = [0] * N
    for pos, i in enumerate(A):
        w[i] = u[pos]
    inv_fn = INV[next(x for x in w if x)]
    w = [M[x][inv_fn] for x in w]
    Gw = [0] * N
    for i in range(N):
        acc = 0
        for j in range(N):
            if G[i][j] and w[j]:
                acc ^= M[G[i][j]][w[j]]
        Gw[i] = acc
    S = {i for i in range(N) if w[i] or Gw[i]}
    assert S.issubset(set(A)) and len(S) <= K
    return w, sorted(S)

def criterion(q):
    a, b, c, d = q
    X, Y = a ^ b, c ^ d
    Z = X ^ Y
    Nq = lambda x, y: SQ[x] ^ M[x][y] ^ SQ[y]
    return bool(X and Y and {a, b} != {c, d} and (M[X][Nq(c, d)] ^ M[Y][Nq(a, b)] ^ M[Z][SQ[Z]]) == 0)

def first_failing_cut(q):
    G = build_gamma(q)
    for A in combinations(range(N), K):
        Ac = [j for j in range(N) if j not in A]
        if left_kernel_vec([[G[i][j] for j in Ac] for i in A], len(Ac)) is not None:
            return list(A)
    return None

def main():
    all_585 = sorted({norm(x) for x in product(range(8), repeat=4) if any(x)})
    assert len(all_585) == 585

    # 1. Exact bijection P^3(F_8) <-> (F_64^2 \ {0}) / F_8^*
    seen_proj = set()
    for q in all_585:
        lp, lm = abcd_to_lambda(q)
        assert lambda_to_abcd(lp, lm) == q
        pair = (lp[0], lp[1], lm[0], lm[1])
        seen_proj.add(norm(pair))
    assert len(seen_proj) == 585

    # 2. Domain, M_00 = s^-1, and exact two-sided reversibility across all 585 x 7 = 4,095 pairs
    adm, sing = 0, 0
    for q in all_585:
        lp, lm = abcd_to_lambda(q)
        for s in range(1, 8):
            y = phi_s(q, s)
            pred = (lp != (s, 0)) and (lm != (s, 0))
            assert (y is not None) == pred
            if y is None:
                sing += 1
            else:
                adm += 1
                assert phi_s(y, INV[s]) == q
                ys = tuple(M[SQ[s]][x] for x in y)
                assert psi_s(ys, s) == q
    assert adm == 3968 and sing == 127

    # 3. Conjugation / non-commutation witnesses
    qw = (1, 2, 5, 2)
    assert act_scale(psi_s(qw, 2), 3) == psi_s(act_scale(qw, 3), M[3][2])
    assert act_scale(psi_s(qw, 2), 3) != psi_s(act_scale(qw, 3), 2)
    assert act_frob(psi_s(qw, 2)) == psi_s(act_frob(qw), SQ[2])
    assert act_frob(psi_s(qw, 2)) != psi_s(act_frob(qw), 2)
    for fn in (act_h2, act_h3):
        assert fn(phi_s(qw, 2)) == phi_s(fn(qw), 2)
        assert fn(psi_s(qw, 2)) == psi_s(fn(qw), 2)
    assert norm(phi_s(qw, 2)) == norm(psi_s(qw, 2)) and phi_s(qw, 2) != psi_s(qw, 2)

    # 4. Universal char-2 binary witnesses for u=0 (e_0+e_1) and u=1 (e_0+e_3)
    for label, supp in [("u=0", [0, 1]), ("u=1", [0, 3])]:
        w = [1 if i in supp else 0 for i in range(N)]
        for a, b in product(range(8), repeat=2):
            if a == 0 and b == 0:
                continue
            q = (a, b, a, b) if label == "u=0" else (a, b, b, a)
            G = build_gamma(q)
            Gw = [0] * N
            for i in range(N):
                for j in supp:
                    Gw[i] ^= G[i][j]
            assert len({i for i in range(N) if w[i] or Gw[i]}) <= K

    # 5. Exact 12-component partition under ~
    rem = set(all_585)
    winners = set()
    counts = Counter()
    comps = []
    while rem:
        q0 = min(rem)
        orb = {q0}
        parent = {q0: None}
        dq = deque([q0])
        while dq:
            cur = dq.popleft()
            edges = [("h3", norm(act_h3(cur))), ("Frob", norm(act_frob(cur)))]
            for s in range(1, 8):
                y = phi_s(cur, s)
                if y is not None:
                    edges.append((f"Phi_{s}", norm(y)))
            for lbl, nxt in edges:
                if nxt not in orb:
                    orb.add(nxt)
                    parent[nxt] = (cur, lbl)
                    dq.append(nxt)
        rem -= orb
        cut = first_failing_cut(q0)
        good = (cut is None)
        assert all(criterion(x) == good for x in orb)
        if good:
            winners.update("".join(map(str, row(x))) for x in orb)
            assert (1, 2, 5, 2) in orb
            path = []
            node = (1, 2, 5, 2)
            while parent[node] is not None:
                prev, lbl = parent[node]
                path.append((prev, lbl, node))
                node = prev
            path.reverse()
            print("WIN_PATH:", path)
        else:
            w, S = verify_witness(q0, cut)
            print(f"FAIL {q0} size={len(orb):2d} A={cut} |S|={len(S)} w={[(i,w[i]) for i in range(N) if w[i]]}")
        counts[(len(orb), good)] += 1
        comps.append((q0, len(orb), good, cut))

    assert len(comps) == 12
    assert sum(sz for _, sz, _, _ in comps) == 585
    assert counts == Counter({(96, False): 4, (16, False): 2, (28, False): 1, (2, False): 1, (84, False): 1, (1, False): 1, (6, False): 1, (48, True): 1})
    expected = set((SCRIPT_DIR / "expected_all17.txt").read_text().split())
    assert winners == expected
    assert len(winners) == 48
    print("EXTENDED_ORBITS_ALL_CHECKS_PASSED (12 components, 4095 pairs, 1 win + 11 fail certs)")

if __name__ == "__main__":
    main()
