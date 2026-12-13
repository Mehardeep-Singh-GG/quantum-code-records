#!/usr/bin/env python3
"""
Clean-Room Certificate Verification & Promotion Gate (certificates/staging/ -> certificates/).

Runs all applicable independent clean-room verifiers on a staged certificate,
verifies non-duplication against audit/huber_table_full_catalog.json, copies verified
certificates to certificates/, and updates certificates/SHA256SUMS.txt.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path("/Users/mac/.gemini/antigravity/scratch/ame-states-record")
VERIFY_DIR = ROOT / "compute" / "verify"
CERT_DIR = ROOT / "certificates"
CATALOG_PATH = ROOT / "audit" / "huber_table_full_catalog.json"


def check_non_duplication(n: int, d: int, allow_benchmark: bool) -> tuple[bool, str]:
    if not CATALOG_PATH.exists():
        return True, "Catalog not found; skipped duplication check"
    catalog = json.loads(CATALOG_PATH.read_text())
    for row in catalog:
        if row.get("n") == n and row.get("D") == d:
            status = row.get("true_2026_status", "")
            if "TRULY OPEN" in status:
                return True, f"Target AME({n},{d}) confirmed {status}"
            if allow_benchmark:
                return True, f"Benchmark/calibration cell AME({n},{d}) status={status} (allowed)"
            return False, f"Target AME({n},{d}) is NOT open (status={status}; note={row.get('note')})"
    # For n > 25 or D > 11 not in catalog: still note
    return True, f"AME({n},{d}) outside n<=25 catalog (check literature manually)"


def run_verifier(cmd: list[str]) -> tuple[bool, str]:
    res = subprocess.run(cmd, capture_output=True, text=True)
    out = (res.stdout + "\n" + res.stderr).strip()
    return res.returncode == 0, out


def update_sha256sums() -> None:
    files = sorted(
        p for p in CERT_DIR.iterdir()
        if p.is_file() and p.name != "SHA256SUMS.txt" and p.suffix == ".json"
    )
    lines = []
    for p in files:
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        lines.append(f"{h}  {p.name}")
    (CERT_DIR / "SHA256SUMS.txt").write_text("\n".join(lines) + ("\n" if lines else ""))


def promote(staging_path: Path, allow_benchmark: bool = False, dry_run: bool = False) -> int:
    data = json.loads(staging_path.read_text())
    ctype = data.get("type") or data.get("cert_type")
    n = int(data["n"])
    d = int(data["d"])

    ok_dup, dup_msg = check_non_duplication(n, d, allow_benchmark)
    print(f"[NON-DUPLICATION] {dup_msg}")
    if not ok_dup:
        return 1

    if ctype == "hsd_mds_fq2":
        k = int(data["k"])
        # Always run C++ clean-room minor checker (fast even for k=9: 48,619 minors in < 20ms)
        cpp_bin = VERIFY_DIR / "cleanroom_verify_mds"
        if not cpp_bin.exists():
            print("[ERROR] cleanroom_verify_mds binary missing; compile cleanroom_verify_mds.cpp first")
            return 1
        ok_cpp, out_cpp = run_verifier([str(cpp_bin), str(staging_path)])
        print(f"[CPP-MDS] ok={ok_cpp} {out_cpp}")
        if not ok_cpp:
            return 1
        # Also run pure sympy/Python verifier (full minors for k<=8; skip-minors+projection for k>=9 if needed, or full)
        py_cmd = [sys.executable, str(VERIFY_DIR / "cleanroom_verify_mds.py"), str(staging_path)]
        ok_py, out_py = run_verifier(py_cmd)
        print(f"[PY-MDS] ok={ok_py} {out_py}")
        if not ok_py:
            return 1
    elif ctype in ("rational_sdp_dual", "rational_shadow"):
        ok_py, out_py = run_verifier([sys.executable, str(VERIFY_DIR / "cleanroom_verify_sdp.py"), str(staging_path)])
        print(f"[PY-SDP] ok={ok_py} {out_py}")
        if not ok_py:
            return 1
    elif ctype == "mixed_phase_kitamura":
        ok_py, out_py = run_verifier([sys.executable, str(VERIFY_DIR / "cleanroom_verify_mixed_phase.py"), str(staging_path)])
        print(f"[PY-MIXED] ok={ok_py} {out_py}")
        if not ok_py:
            return 1
    elif ctype == "exact_algebraic_tensor":
        ok_py, out_py = run_verifier([sys.executable, str(VERIFY_DIR / "cleanroom_verify_tensor.py"), str(staging_path)])
        print(f"[PY-TENSOR] ok={ok_py} {out_py}")
        if not ok_py:
            return 1
    elif ctype == "additive_fq_graph":
        ok_py, out_py = run_verifier([sys.executable, str(VERIFY_DIR / "cleanroom_verify_binary_graph.py"), str(staging_path)])
        print(f"[PY-GRAPH] ok={ok_py} {out_py}")
        if not ok_py:
            return 1
    elif ctype == "fq_graph_state":
        cmd = [sys.executable, str(VERIFY_DIR / "cleanroom_verify_fq_graph.py"), str(staging_path)]
        if int(data.get("p", 0)) == 2 or (int(data.get("q", data["d"])) & (int(data.get("q", data["d"])) - 1)) == 0:
            cmd.append("--binary-crosscheck")
        ok_py, out_py = run_verifier(cmd)
        print(f"[PY-FQ-GRAPH] ok={ok_py} {out_py}")
        if not ok_py:
            return 1
    else:
        print(f"[ERROR] Unknown certificate type: {ctype}")
        return 1

    if dry_run:
        print("[DRY-RUN] Verified cleanly; not copied to certificates/.")
        return 0

    dest = CERT_DIR / staging_path.name
    shutil.copy2(staging_path, dest)
    update_sha256sums()
    print(f"[PROMOTED] {staging_path.name} -> {dest} (SHA256SUMS.txt updated)")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify and promote staged AME certificates")
    parser.add_argument("staging_path", type=Path)
    parser.add_argument("--allow-benchmark", action="store_true", help="Allow promoting calibration/already-known benchmarks")
    parser.add_argument("--dry-run", action="store_true", help="Verify without copying to certificates/")
    args = parser.parse_args()
    return promote(args.staging_path, allow_benchmark=args.allow_benchmark, dry_run=args.dry_run)


if __name__ == "__main__":
    sys.exit(main())
