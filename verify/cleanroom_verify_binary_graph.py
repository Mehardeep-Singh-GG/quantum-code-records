#!/usr/bin/env python3
"""
Independent Clean-Room Verifier for Additive Binary-Graph Stabilizer Certificates (additive_fq_graph).
Handles q = 2^m qudit graph states (e.g., 28-qubit binary graphs for AME(14,4) / 26-qubit AME(13,4)).

Verifies:
  1. Gamma is (m*n) x (m*n) symmetric zero-diagonal binary matrix over F_2.
  2. For ALL (n choose floor(n/2)) balanced cuts (A, T), the F_2 submatrix
     Gamma[T_qubits, A_qubits] has full column rank m * floor(n/2).
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
import time
from pathlib import Path
from typing import Any


def reject_float(s: str) -> Any:
    raise ValueError(f"Floating-point literal '{s}' strictly forbidden in additive_fq_graph certificate")


def rank_f2(rows_int: list[int], ncols: int) -> int:
    """Exact Gaussian elimination over F_2 using Python arbitrary-precision bitmasks."""
    basis: list[int] = []
    for x in rows_int:
        for b in basis:
            lsb = b & -b
            if x & lsb:
                x ^= b
        if x:
            basis.append(x)
            if len(basis) == ncols:
                return ncols
    return len(basis)


def verify_certificate(path: Path) -> tuple[bool, dict[str, Any]]:
    t0 = time.perf_counter()
    data = json.loads(path.read_text(), parse_float=reject_float)
    ctype = data.get("type") or data.get("cert_type") or data.get("certificate_type")
    if ctype != "additive_fq_graph":
        return False, {"error": f"Expected type additive_fq_graph, got {ctype}"}

    n = int(data["n"])
    d = int(data["d"])
    if d <= 1 or (d & (d - 1)) != 0:
        return False, {"error": f"d={d} must be a power of 2 for additive binary graph"}
    m = d.bit_length() - 1
    N_q = m * n

    G = data.get("Gamma") or data.get("full_gamma") or data.get("G")
    if G is None:
        return False, {"error": "Missing Gamma matrix"}
    if len(G) != N_q or any(len(r) != N_q for r in G):
        return False, {"error": f"Gamma must be {N_q}x{N_q}"}
    G_bin: list[list[int]] = []
    for row in G:
        b_row: list[int] = []
        for v in row:
            if isinstance(v, bool) or not isinstance(v, int) or v not in (0, 1):
                return False, {"error": f"Gamma entries must strictly be integers 0 or 1, got {v!r}"}
            b_row.append(v)
        G_bin.append(b_row)
    for i in range(N_q):
        if G_bin[i][i] != 0:
            return False, {"error": f"Gamma diagonal nonzero at ({i},{i})"}
        for j in range(i + 1, N_q):
            if G_bin[i][j] != G_bin[j][i]:
                return False, {"error": f"Gamma not symmetric at ({i},{j})"}

    k = n // 2
    target_rank = m * k
    cuts_checked = 0
    for A in itertools.combinations(range(n), k):
        A_set = set(A)
        T = [j for j in range(n) if j not in A_set]
        a_qubits = [m * a + da for a in A for da in range(m)]
        t_qubits = [m * t + dt for t in T for dt in range(m)]
        rows_int = []
        for tq in t_qubits:
            row_val = 0
            g_row = G_bin[tq]
            for bit_pos, aq in enumerate(a_qubits):
                if g_row[aq]:
                    row_val |= 1 << bit_pos
            rows_int.append(row_val)
        if rank_f2(rows_int, target_rank) < target_rank:
            return False, {"error": f"Cut A={A} failed full F_2 rank {target_rank}"}
        cuts_checked += 1

    elapsed = time.perf_counter() - t0
    return True, {
        "status": "PASS",
        "n": n,
        "d": d,
        "m": m,
        "cuts_checked": cuts_checked,
        "elapsed_sec": round(elapsed, 4),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Clean-room additive_fq_graph verifier")
    parser.add_argument("cert_path", type=Path)
    args = parser.parse_args()
    ok, info = verify_certificate(args.cert_path)
    print(json.dumps(info, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
