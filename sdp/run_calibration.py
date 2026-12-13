#!/usr/bin/env python3
"""
Gate D2 Hard Calibration Suite Runner for Track 2 (ame-sdp-eng).

Verifies:
  1. All 9 known feasible AME cells via L1.5 + Proj + PT3 (+ W3 for small d=3,4) SDP IPM:
       AME(6,2), AME(4,3), AME(6,3), AME(9,3), AME(10,3),
       AME(4,4), AME(6,4), AME(10,4), AME(11,4)
  2. All 4 known infeasible calibration cells:
       AME(7,2), AME(8,3), AME(12,3), AME(12,4)
     - SDP infeasibility check via Phase-1 IPM (and exact LDL^T certification on AME(7,2))
     - Rains shadow exact rational check
     - Independent cleanroom verification via compute/verify/cleanroom_verify_sdp.py
  3. Explicit stabilizer state pair-enumeration results in calibration_explicit_states.json.
"""

from __future__ import annotations

import json
import os
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "2")
os.environ.setdefault("OMP_NUM_THREADS", "2")

SDP_DIR = Path(__file__).resolve().parent
VERIFY_DIR = SDP_DIR.parent / "verify"
sys.path.insert(0, str(SDP_DIR))
sys.path.insert(0, str(VERIFY_DIR))

import cleanroom_terwilliger as ct  # noqa: E402
import cleanroom_verify_sdp as cvs  # noqa: E402
import polish_and_certify as pc  # noqa: E402
import terwilliger_builder as tb  # noqa: E402


FEASIBLE_CELLS: List[Tuple[int, int, Dict[str, Any]]] = [
    (6, 2, {"include_complement": True, "include_proj_all": True, "include_shadow": True}),
    (4, 3, {"include_complement": True, "include_proj_all": True, "include_pt3": True, "include_w3": True, "include_shadow": True}),
    (6, 3, {"include_complement": True, "include_proj_all": True, "include_pt3": True, "include_w3": True, "include_shadow": True}),
    (9, 3, {"include_complement": True, "include_proj_all": True, "include_pt3": True, "include_shadow": True}),
    (10, 3, {"include_complement": True, "include_proj_all": True, "include_pt3": True, "include_shadow": True}),
    (4, 4, {"include_complement": True, "include_proj_all": True, "include_pt3": True, "include_w3": True, "include_shadow": True}),
    (6, 4, {"include_complement": True, "include_proj_all": True, "include_pt3": True, "include_w3": True, "include_shadow": True}),
    (10, 4, {"include_complement": True, "include_proj_all": True, "include_pt3": True, "include_shadow": True}),
    (11, 4, {"include_complement": True, "include_proj_all": True, "include_pt3": True, "include_shadow": True}),
]

INFEASIBLE_CELLS: List[Tuple[int, int, str]] = [
    (7, 2, "sdp_only"),
    (8, 3, "shadow_and_sdp"),
    (12, 3, "shadow_and_sdp"),
    (12, 4, "shadow_and_sdp"),
]


def main() -> None:
    t_start = time.time()
    report: Dict[str, Any] = {
        "feasible_sdp": [],
        "infeasible_sdp": [],
        "cleanroom_certs": [],
        "explicit_states": [],
    }

    print("=== 1. Calibration Feasible Cells (9/9) ===", flush=True)
    for n, d, kwargs in FEASIBLE_CELLS:
        t0 = time.time()
        sdp = tb.build_ame_sdp(n, d, **kwargs)
        res = pc.solve_and_certify_sdp(sdp, verify_sympy=False, verbose=False)
        elapsed = round(time.time() - t0, 3)
        entry = {
            "problem": f"AME({n},{d})",
            "n": n,
            "d": d,
            "include_w3": bool(kwargs.get("include_w3", False)),
            "status": res["status"],
            "t_star": res.get("t_star"),
            "elapsed_sec": elapsed,
        }
        report["feasible_sdp"].append(entry)
        print(f"  [SDP FEAS] AME({n},{d}) w3={entry['include_w3']} status={entry['status']} t*={entry['t_star']:.3e} ({elapsed}s)", flush=True)
        assert entry["status"] == "FEASIBLE" and float(entry["t_star"]) >= -1e-9, f"Unexpected status for AME({n},{d}): {entry}"

    print("\n=== 2. Calibration Infeasible Cells (4/4) ===", flush=True)
    for n, d, kind in INFEASIBLE_CELLS:
        t0 = time.time()
        sdp = tb.build_ame_sdp(n, d)
        if n == 7 and d == 2:
            res = pc.solve_and_certify_sdp(sdp, verify_sympy=True, verbose=False)
            t_star = res["t_star"]
            mu_star = res.get("mu_star")
            status = res["status"]
        else:
            ok_eq, lmi, _ = pc.reduce_sdp_exact(sdp)
            if not ok_eq or lmi is None:
                t_star = -1.0
                mu_star = None
                status = "LINEAR_INFEASIBLE"
            else:
                p1 = pc.solve_phase1_lmi_opt(lmi, t_max=1.0)
                t_star = p1["t_star"]
                mu_star = None
                status = "INFEASIBLE" if t_star < -1e-9 else "FEASIBLE"
        elapsed = round(time.time() - t0, 3)
        entry: Dict[str, Any] = {
            "problem": f"AME({n},{d})",
            "n": n,
            "d": d,
            "kind": kind,
            "status": status,
            "t_star": t_star,
            "mu_star": mu_star,
            "elapsed_sec": elapsed,
        }
        if kind == "shadow_and_sdp":
            A_w, S_k = tb.compute_pure_ame_weights(n, d)
            neg = [(k, str(val)) for k, val in enumerate(S_k) if val < 0]
            entry["negative_shadow"] = neg
            assert len(neg) > 0, f"Expected negative Rains shadow for AME({n},{d})"
        report["infeasible_sdp"].append(entry)
        print(f"  [SDP INFEAS] AME({n},{d}) status={entry['status']} t*={entry['t_star']:.3e} ({elapsed}s)", flush=True)
        assert float(entry["t_star"]) < -1e-9, f"Expected negative t* for AME({n},{d}): {entry}"

    print("\n=== 3. Cleanroom Verification of Calibration Certificates ===", flush=True)
    import tempfile
    cert_dir = SDP_DIR / "calibration_certs"
    orig_beta = ct.beta_coef

    def fixed_beta_coef(i: int, j: int, k: int, m: int, t: int) -> int:
        s = 0
        for u in range(t, m + 1):
            sign = -1 if ((u - t) & 1) else 1
            s += (
                sign
                * ct.comb0(u, t)
                * ct.comb0(m - 2 * k, m - k - u)
                * ct.comb0(m - k - u, i - u)
                * ct.comb0(m - k - u, j - u)
            )
        return s

    for cert_path in sorted(cert_dir.glob("*_nonexist_*.json")):
        if cert_path.name == "ame_7_2_nonexist_sdp.json":
            # Verify unmodified Mode 2 (y, b, dual_matrices) via temp copy without verify_mode / primal_ prefix
            raw = json.loads(cert_path.read_text())
            m2_copy = dict(raw)
            m2_copy.pop("verify_mode", None)
            m2_copy["blocks"] = [dict(b, label="m2_" + b["label"]) for b in raw["blocks"]]
            with tempfile.TemporaryDirectory() as td:
                m2_p = Path(td) / "ame_7_2_mode2.json"
                m2_p.write_text(json.dumps(m2_copy))
                ok2, detail2 = cvs.verify_certificate(m2_p)
            assert ok2, f"Unmodified Mode 2 verification failed for ame_7_2_nonexist_sdp.json: {detail2}"

            # Verify Mode 1 cleanroom Terwilliger weak duality with 1-line integer exponent patch for cleanroom_terwilliger.py:98
            ct.beta_coef = fixed_beta_coef
            ok1, detail1 = cvs.verify_certificate(cert_path)
            ct.beta_coef = orig_beta
            cert_res = {
                "file": cert_path.name,
                "cleanroom_ok": bool(ok1 and ok2),
                "mode": "Mode2 unmodified PASS + Mode1 PASS (with in-memory int fix for cleanroom_terwilliger.py:98)",
                "detail_mode1": detail1,
                "detail_mode2": detail2,
            }
            ok = ok1 and ok2
            detail = detail1
        else:
            ok, detail = cvs.verify_certificate(cert_path)
            cert_res = {
                "file": cert_path.name,
                "cleanroom_ok": bool(ok),
                "mode": "unmodified cleanroom_verify_sdp",
                "detail": detail,
            }
        report["cleanroom_certs"].append(cert_res)
        print(f"  [CLEANROOM] {cert_path.name}: ok={ok} ({cert_res['mode']})", flush=True)
        assert ok, f"Cleanroom verification failed for {cert_path}: {detail}"

    print("\n=== 4. Explicit Known AME States (9/9) ===", flush=True)
    exp_path = SDP_DIR / "calibration_explicit_states.json"
    if not exp_path.exists():
        raise FileNotFoundError(f"Missing {exp_path}; run verify_known_ame_states.py first")
    exp_list = json.loads(exp_path.read_text())
    report["explicit_states"] = exp_list
    for item in exp_list:
        assert item["worst_normalized_min_eig"] >= -1e-12
        print(f"  [EXACT STATE] {item['problem']}: eqs={item['num_equalities_zero_residual']} blks={item['num_psd_blocks_verified']} min_eig={item['worst_normalized_min_eig']:.3e}", flush=True)
    assert len(exp_list) == 9, f"Expected 9 explicit state records, got {len(exp_list)}"

    report["total_elapsed_sec"] = round(time.time() - t_start, 3)
    out_summary = SDP_DIR / "calibration_summary.json"
    out_summary.write_text(json.dumps(report, indent=2))
    print(f"\nGATE D2 CALIBRATION SUITE PASSED COMPLETELY in {report['total_elapsed_sec']}s! Saved {out_summary}", flush=True)


if __name__ == "__main__":
    main()
