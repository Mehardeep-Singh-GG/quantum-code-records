#!/usr/bin/env python3
"""Exact pure-Python verifier for the AME(15,8) and AME(17,8) circulant witnesses
and all four length-17 full-equivalence class representatives."""

from itertools import combinations


def mul(a, b):
    r = 0
    for _ in range(3):
        if b & 1:
            r ^= a
        a = (a << 1) ^ (0b1011 if a & 4 else 0)  # x^3 + x + 1
        b >>= 1
    return r


def inv(a):
    return next(x for x in range(1, 8) if mul(a, x) == 1)


def full_rank(rows, m):
    piv = 0
    for c in range(m):
        for r in range(piv, len(rows)):
            if rows[r][c]:
                rows[piv], rows[r] = rows[r], rows[piv]
                break
        else:
            continue
        s = inv(rows[piv][c])
        p = [mul(x, s) for x in rows[piv]]
        rows[piv] = p
        for r in range(len(rows)):
            if r != piv and rows[r][c]:
                f = rows[r][c]
                rows[r] = [x ^ mul(f, y) for x, y in zip(rows[r], p)]
        piv += 1
    return piv == len(rows)


def check_circulant(half, label=None):
    n, k = 2 * len(half) + 1, len(half)
    row = [0] + half + half[::-1]
    cuts = [(A, [j for j in range(n) if j not in A]) for A in combinations(range(n), k)]
    bad = sum(
        not full_rank([[row[(j - i) % n] for j in T] for i in A], n - k)
        for A, T in cuts
    )
    tag = label if label is not None else f"AME({n},8)"
    print(f"{tag}: g={half}, checked {len(cuts)} cuts, rank-deficient = {bad}")
    assert bad == 0, f"{tag} failed with {bad} rank-deficient cuts"


def main():
    # Verify x^3 + x + 1 has no root in F_2 and field axioms spot-check
    for x in (0, 1):
        assert (x**3 ^ x ^ 1) != 0
    for a in range(1, 8):
        assert mul(a, inv(a)) == 1

    # Primary witnesses of Theorem 1.1
    check_circulant([1, 1, 6, 7, 2, 0, 0], label="AME(15,8) primary")
    check_circulant([1, 2, 5, 1, 5, 2, 2, 2], label="AME(17,8) primary (12515222)")

    # All four lex-least length-17 class representatives modulo (F_8^* x| Gal) x (Z_17^* / {+-1})
    reps = ["12212552", "12212662", "12313662", "12616332"]
    for rep in reps:
        half = [int(ch) for ch in rep]
        # Verify multiplier-4 invariance: g(4d mod 17) = g(d)
        for d in range(1, 9):
            md = (4 * d) % 17
            md = min(md, 17 - md)
            assert half[d - 1] == half[md - 1], f"{rep} not C_4 invariant at d={d}"
        check_circulant(half, label=f"AME(17,8) class rep {rep}")


if __name__ == "__main__":
    main()
