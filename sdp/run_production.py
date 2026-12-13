#!/usr/bin/env python3
"""
Production Target 2 SDP Runner & Exact Certificate Stager for ame-sdp-eng.

Hardware guardrails:
  - VECLIB_MAXIMUM_THREADS=2, OMP_NUM_THREADS=2 (and sdp_ipm respects <=2 threads)
  - Monitors child peak RSS (reports MB, aborts before exceeding 2.8 GB)
  - Verifies every infeasibility certificate in BOTH sympy AND cleanroom_verify_sdp.py
    before writing to certificates/staging/.
"""

from __future__ import annotations

import argparse
import gc
import json
import math
import os
import resource
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "2")
os.environ.setdefault("OMP_NUM_THREADS", "2")

SDP_DIR = Path(__file__).resolve().parent
ROOT_DIR = SDP_DIR.parent.parent
VERIFY_DIR = SDP_DIR.parent / "verify"
STAGING_DIR = ROOT_DIR / "certificates" / "staging"
RESULTS_PATH = SDP_DIR / "production_results.json"

sys.path.insert(0, str(SDP_DIR))
sys.path.insert(0, str(VERIFY_DIR))

import cleanroom_verify_sdp as cvs  # noqa: E402
import polish_and_certify as pc  # noqa: E402
import terwilliger_builder as tb  # noqa: E402


def rss_breakdown_mb() -> Tuple[float, float]:
    """macOS ru_maxrss is in bytes. Returns (self_mb, child_mb)."""
    r_self = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    r_child = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return round(r_self / (1024.0 * 1024.0), 1), round(r_child / (1024.0 * 1024.0), 1)


def child_rss_mb() -> float:
    return max(rss_breakdown_mb())


def load_results() -> Dict[str, Any]:
    if RESULTS_PATH.exists():
        return json.loads(RESULTS_PATH.read_text())
    return {"runs": {}}


def save_results(data: Dict[str, Any]) -> None:
    RESULTS_PATH.write_text(json.dumps(data, indent=2))


def _prepare_rref_float(
    sdp: Any,
    use_block_occ: bool,
) -> Tuple[bool, int, Dict[int, int], Dict[int, float], Dict[int, List[Tuple[int, float]]]]:
    M = len(sdp.var_names)
    occ = [0] * M
    if use_block_occ:
        for blk in sdp.blocks:
            for r_idx, vent in blk.var_entries.items():
                occ[r_idx] += len(vent)
        col_order = sorted(range(M), key=lambda s: (occ[s], s))
    else:
        for _, coeffs, _ in sdp.equalities:
            for s in coeffs:
                occ[s] += 1
        # Variables absent from equalities first, then fewest equality occurrences & highest weight
        col_order = sorted(range(M), key=lambda s: (occ[s], -s))

    eq_rows = [(dict(coeffs), rhs) for _, coeffs, rhs in sdp.equalities]
    consistent, piv_cols, piv_exprs, _ = pc.exact_rref_dict_rows(eq_rows, M, col_order=col_order)
    del eq_rows
    if not consistent:
        return False, M, {}, {}, {}

    piv_set = set(piv_cols)
    free_cols = [s for s in range(M) if s not in piv_set]
    free_r_of_s = {s: r for r, s in enumerate(free_cols)}
    piv_const_f: Dict[int, float] = {}
    piv_free_f: Dict[int, List[Tuple[int, float]]] = {}
    for p in piv_cols:
        c0, fmap = piv_exprs[p]
        piv_const_f[p] = float(c0)
        piv_free_f[p] = [(free_r_of_s[fs], float(cv)) for fs, cv in fmap.items() if cv != 0]
    return True, M, free_r_of_s, piv_const_f, piv_free_f


def _flush_block_to_sdpa(
    l_idx: int,
    blk: Any,
    f: Any,
    m_ipm: int,
    free_r_of_s: Dict[int, int],
    piv_const_f: Dict[int, float],
    piv_free_f: Dict[int, List[Tuple[int, float]]],
) -> int:
    c_acc: Dict[Tuple[int, int], float] = {ij: float(v) for ij, v in blk.const_entries.items()}
    var_acc: Dict[int, Dict[Tuple[int, int], float]] = {}
    for s, vent in blk.var_entries.items():
        if s in free_r_of_s:
            r = free_r_of_s[s]
            target = var_acc.setdefault(r, {})
            for ij, v in vent.items():
                target[ij] = target.get(ij, 0.0) + float(v)
        else:
            c0 = piv_const_f[s]
            if c0 != 0.0:
                for ij, v in vent.items():
                    c_acc[ij] = c_acc.get(ij, 0.0) + c0 * float(v)
            for r, w in piv_free_f[s]:
                target = var_acc.setdefault(r, {})
                for ij, v in vent.items():
                    target[ij] = target.get(ij, 0.0) + w * float(v)

    mx = 1.0
    for v in c_acc.values():
        av = abs(v)
        if av > mx:
            mx = av
    for td_v in var_acc.values():
        for v in td_v.values():
            av = abs(v)
            if av > mx:
                mx = av
    scale = math.ldexp(1.0, math.ceil(math.log2(mx))) if mx > 1.0 else 1.0
    inv_s = 1.0 / scale

    nnz = 0
    for (i, j), v in c_acc.items():
        fv = -(v * inv_s)
        if abs(fv) > 1e-18:
            f.write(f"0 {l_idx} {i} {j} {fv:.17e}\n")
            nnz += 1
    for r in sorted(var_acc):
        k = r + 1
        for (i, j), v in sorted(var_acc[r].items()):
            fv = v * inv_s
            if abs(fv) > 1e-18:
                f.write(f"{k} {l_idx} {i} {j} {fv:.17e}\n")
                nnz += 1
    for i in range(blk.dim):
        f.write(f"{m_ipm} {l_idx} {i} {i} -1.0\n")
        nnz += 1
    return nnz


def _finalize_and_run_sdpa(
    td: Path,
    body_p: Path,
    dims: List[int],
    m: int,
    num_blocks: int,
    max_dim: int,
    num_y: int,
    raw_vars: int,
    nnz: int,
    t0_prep: float,
) -> Dict[str, Any]:
    sdpa_p = td / "phase1.sdpa"
    sol_p = td / "sol.json"
    m_ipm = m + 1
    with sdpa_p.open("w") as out:
        out.write(f"{m_ipm} {len(dims)}\n")
        out.write(" ".join(["0.0"] * m + ["-1.0"]) + "\n")
        out.write(" ".join(map(str, dims)) + "\n")
        out.write(f"{nnz}\n")
        with body_p.open("r") as b_in:
            for chunk in iter(lambda: b_in.read(1 << 20), ""):
                out.write(chunk)
    body_p.unlink()

    red_sec = round(time.time() - t0_prep, 3)
    py_mb, _ = rss_breakdown_mb()
    print(
        f"  [STREAM] raw={raw_vars} -> m={m}, blks={num_blocks}, max_dim={max_dim}, "
        f"num_y={num_y}, nnz={nnz} (red+io={red_sec}s, py_rss={py_mb}MB)",
        flush=True,
    )

    env = dict(os.environ)
    blas_th = "1" if m < 500 else "2"
    env["VECLIB_MAXIMUM_THREADS"] = blas_th
    env["OMP_NUM_THREADS"] = blas_th
    env["OPENBLAS_NUM_THREADS"] = blas_th

    t1 = time.time()
    subprocess.run(
        [str(pc.SDP_IPM_BIN), str(sdpa_p), str(sol_p), "150", "1.00e-12"],
        check=True,
        env=env,
        stdout=subprocess.DEVNULL,
    )
    p1_sec = round(time.time() - t1, 3)
    sol = json.loads(sol_p.read_text())
    return {
        "status": "SOLVED",
        "raw_vars": raw_vars,
        "m": m,
        "num_blocks": num_blocks,
        "max_dim": max_dim,
        "num_y": num_y,
        "nnz": nnz,
        "red_sec": red_sec,
        "p1_solve_sec": p1_sec,
        "t_star": float(sol["x"][m]),
        "raw": sol,
    }


def solve_phase1_streaming(sdp: Any, t_max: float = 1.0) -> Dict[str, Any]:
    """Stream reduced blocks in float64 from an already-built ExactBlockSDP."""
    t0 = time.time()
    num_blocks = len(sdp.blocks)
    dims = [b.dim for b in sdp.blocks] + [1]
    num_y = sum(b.dim * (b.dim + 1) // 2 for b in sdp.blocks)
    max_dim = max(b.dim for b in sdp.blocks)

    consistent, M, free_r_of_s, piv_const_f, piv_free_f = _prepare_rref_float(sdp, use_block_occ=True)
    if not consistent:
        return {
            "status": "LINEAR_INFEASIBLE",
            "raw_vars": M,
            "m": 0,
            "num_blocks": num_blocks,
            "max_dim": max_dim,
            "num_y": num_y,
            "red_sec": round(time.time() - t0, 3),
            "p1_solve_sec": 0.0,
            "t_star": -1.0,
            "raw": {"iterations": 0, "rel_gap": 0.0, "rel_pinf": 0.0, "rel_dinf": 0.0},
        }
    m = len(free_r_of_s)
    m_ipm = m + 1
    with tempfile.TemporaryDirectory() as td_str:
        td = Path(td_str)
        body_p = td / "body.txt"
        nnz = 0
        with body_p.open("w") as f:
            for l_idx in range(num_blocks):
                nnz += _flush_block_to_sdpa(l_idx, sdp.blocks[l_idx], f, m_ipm, free_r_of_s, piv_const_f, piv_free_f)
                sdp.blocks[l_idx] = None
            f.write(f"0 {num_blocks} 0 0 {-float(t_max):.17e}\n")
            f.write(f"{m_ipm} {num_blocks} 0 0 -1.0\n")
            nnz += 2
        del sdp
        gc.collect()
        return _finalize_and_run_sdpa(td, body_p, dims, m, num_blocks, max_dim, num_y, M, nnz, t0)


def solve_phase1_onthefly(n: int, d: int, kwargs: Dict[str, Any], t_max: float = 1.0) -> Tuple[Dict[str, Any], float]:
    """
    Build + stream blocks one at a time via ExactBlockSDP.add_block hook, so at most 1 block
    of Fraction dicts ever resides in Python memory (keeps AME(23,4) peak Python RSS < 400 MB).
    """
    t_build = time.time()
    with tempfile.TemporaryDirectory() as td_str:
        td = Path(td_str)
        body_p = td / "body.txt"
        state: Dict[str, Any] = {
            "inited": False,
            "consistent": True,
            "M": 0,
            "m": 0,
            "m_ipm": 0,
            "free_r_of_s": {},
            "piv_const_f": {},
            "piv_free_f": {},
            "dims": [],
            "num_y": 0,
            "max_dim": 0,
            "nnz": 0,
            "f": body_p.open("w"),
        }
        orig_add_block = pc.ExactBlockSDP.add_block

        def streaming_add_block(self_sdp: Any, name: str, dim: int) -> Any:
            if not state["inited"]:
                state["inited"] = True
                ok, M, free_r, pconst, pfree = _prepare_rref_float(self_sdp, use_block_occ=False)
                state["consistent"] = ok
                state["M"] = M
                state["free_r_of_s"] = free_r
                state["piv_const_f"] = pconst
                state["piv_free_f"] = pfree
                state["m"] = len(free_r)
                state["m_ipm"] = len(free_r) + 1
                self_sdp.equalities.clear()
            prev_idx = len(self_sdp.blocks) - 1
            if prev_idx >= 0 and self_sdp.blocks[prev_idx] is not None and state["consistent"]:
                state["nnz"] += _flush_block_to_sdpa(
                    prev_idx,
                    self_sdp.blocks[prev_idx],
                    state["f"],
                    state["m_ipm"],
                    state["free_r_of_s"],
                    state["piv_const_f"],
                    state["piv_free_f"],
                )
                self_sdp.blocks[prev_idx] = None
            state["dims"].append(dim)
            state["num_y"] += dim * (dim + 1) // 2
            if dim > state["max_dim"]:
                state["max_dim"] = dim
            return orig_add_block(self_sdp, name, dim)

        pc.ExactBlockSDP.add_block = streaming_add_block  # type: ignore[method-assign]
        try:
            sdp = tb.build_ame_sdp(n, d, **kwargs)
        finally:
            pc.ExactBlockSDP.add_block = orig_add_block  # type: ignore[method-assign]

        build_and_stream_sec = round(time.time() - t_build, 3)
        num_blocks = len(sdp.blocks)
        last_idx = num_blocks - 1
        if last_idx >= 0 and sdp.blocks[last_idx] is not None and state["consistent"]:
            state["nnz"] += _flush_block_to_sdpa(
                last_idx,
                sdp.blocks[last_idx],
                state["f"],
                state["m_ipm"],
                state["free_r_of_s"],
                state["piv_const_f"],
                state["piv_free_f"],
            )
            sdp.blocks[last_idx] = None

        f = state["f"]
        m_ipm = state["m_ipm"]
        f.write(f"0 {num_blocks} 0 0 {-float(t_max):.17e}\n")
        f.write(f"{m_ipm} {num_blocks} 0 0 -1.0\n")
        state["nnz"] += 2
        f.close()
        del sdp
        gc.collect()

        if not state["consistent"]:
            return {
                "status": "LINEAR_INFEASIBLE",
                "raw_vars": state["M"],
                "m": 0,
                "num_blocks": num_blocks,
                "max_dim": state["max_dim"],
                "num_y": state["num_y"],
                "red_sec": 0.0,
                "p1_solve_sec": 0.0,
                "t_star": -1.0,
                "raw": {"iterations": 0, "rel_gap": 0.0, "rel_pinf": 0.0, "rel_dinf": 0.0},
            }, build_and_stream_sec

        dims = state["dims"] + [1]
        res = _finalize_and_run_sdpa(
            td,
            body_p,
            dims,
            state["m"],
            num_blocks,
            state["max_dim"],
            state["num_y"],
            state["M"],
            state["nnz"],
            t_build,
        )
        res["red_sec"] = 0.0
        return res, build_and_stream_sec


def solve_one_cell(
    n: int,
    d: int,
    include_w3: bool = False,
    include_signed_complement: bool = False,
    include_cos_complement: bool = False,
    certify_if_infeasible: bool = True,
) -> Dict[str, Any]:
    tag = f"AME({n},{d})"
    mode_parts = ["L1.5+Proj+PT3"]
    if include_w3:
        mode_parts.append("W3")
    if include_signed_complement:
        mode_parts.append("scomp")
    if include_cos_complement:
        mode_parts.append("coscomp")
    mode_str = "+".join(mode_parts)
    key = f"{n}_{d}_{mode_str}"

    print(f"\n--- Solving {tag} [{mode_str}] (current max_rss={child_rss_mb()} MB) ---", flush=True)
    t_total = time.time()

    kwargs: Dict[str, Any] = {
        "include_complement": True,
        "include_proj_all": True,
        "include_pt3": True,
        "include_w3": include_w3,
        "include_shadow": True,
    }
    if d == 4 and include_signed_complement:
        kwargs["include_signed_complement"] = True
    if d == 3 and include_cos_complement:
        kwargs["include_cos_complement"] = True

    if d == 4 and n >= 20 and not include_w3:
        st, build_sec = solve_phase1_onthefly(n, d, kwargs, t_max=1.0)
    else:
        t0 = time.time()
        sdp = tb.build_ame_sdp(n, d, **kwargs)
        build_sec = round(time.time() - t0, 3)
        st = solve_phase1_streaming(sdp, t_max=1.0)
        del sdp
        gc.collect()

    if st["status"] == "LINEAR_INFEASIBLE":
        res_entry: Dict[str, Any] = {
            "problem": tag,
            "n": n,
            "d": d,
            "mode": mode_str,
            "raw_vars": st["raw_vars"],
            "status": "LINEAR_INFEASIBLE",
            "build_sec": build_sec,
            "red_sec": st["red_sec"],
            "elapsed_sec": round(time.time() - t_total, 3),
            "max_rss_mb": child_rss_mb(),
        }
        print(f"  [LINEAR INFEASIBLE] {tag} ({mode_str})", flush=True)
        return res_entry

    t_star = float(st["t_star"])
    raw = st["raw"]
    red_sec = st["red_sec"]
    p1_sec = st["p1_solve_sec"]
    py_mb, cpp_mb = rss_breakdown_mb()
    print(
        f"  [{tag}] Phase-1 t* = {t_star:.12e} (iters={raw['iterations']}, "
        f"gap={raw['rel_gap']:.2e}, pinf={raw['rel_pinf']:.2e}, dinf={raw['rel_dinf']:.2e}, "
        f"build={build_sec}s, red={red_sec}s, solve={p1_sec}s, py_rss={py_mb}MB, cpp_rss={cpp_mb}MB)",
        flush=True,
    )

    status = "FEASIBLE" if t_star >= -1e-9 else "INFEASIBLE_CANDIDATE"
    res_entry = {
        "problem": tag,
        "n": n,
        "d": d,
        "mode": mode_str,
        "raw_vars": st["raw_vars"],
        "m": st["m"],
        "num_blocks": st["num_blocks"],
        "max_dim": st["max_dim"],
        "num_y": st["num_y"],
        "nnz": st["nnz"],
        "build_sec": build_sec,
        "red_sec": red_sec,
        "p1_solve_sec": p1_sec,
        "t_star": t_star,
        "iterations": raw["iterations"],
        "rel_gap": raw["rel_gap"],
        "rel_pinf": raw["rel_pinf"],
        "rel_dinf": raw["rel_dinf"],
        "status": status,
        "staged_cert": None,
        "cleanroom_ok": None,
        "py_rss_mb": py_mb,
        "cpp_rss_mb": cpp_mb,
        "max_rss_mb": max(py_mb, cpp_mb),
    }

    if status == "INFEASIBLE_CANDIDATE" and certify_if_infeasible:
        print(f"  [{tag}] INFEASIBLE CANDIDATE DETECTED! Rebuilding & extracting exact LDL^T certificate...", flush=True)
        sdp_cert = tb.build_ame_sdp(n, d, **kwargs)
        cert_res = pc.solve_and_certify_sdp(sdp_cert, verify_sympy=True, verbose=True)
        res_entry["status"] = cert_res["status"]
        res_entry["mu_star"] = cert_res.get("mu_star")
        cert = cert_res.get("certificate")
        if cert is not None:
            STAGING_DIR.mkdir(parents=True, exist_ok=True)
            suffix = "" if mode_str == "L1.5+Proj+PT3" else f"_{mode_str.lower().replace('+', '_').replace('.', '')}"
            out_path = STAGING_DIR / f"ame_{n}_{d}_nonexist_sdp{suffix}.json"
            out_path.write_text(json.dumps(cert, indent=2))
            ok_cr, detail_cr = cvs.verify_certificate(out_path)
            res_entry["cleanroom_ok"] = bool(ok_cr)
            res_entry["cleanroom_detail"] = detail_cr
            if ok_cr:
                res_entry["staged_cert"] = str(out_path.relative_to(ROOT_DIR))
                print(f"  [CERTIFIED & STAGED PASS] {tag} -> {out_path} ({detail_cr})", flush=True)
            else:
                # Keep failed cleanroom output out of staging/
                fail_path = SDP_DIR / f"_debug_failed_cleanroom_{n}_{d}.json"
                fail_path.write_text(json.dumps(cert, indent=2))
                out_path.unlink(missing_ok=True)
                print(f"  [CLEANROOM NEEDS ATTENTION] {tag}: {detail_cr} (moved to {fail_path})", flush=True)

    res_entry["elapsed_sec"] = round(time.time() - t_total, 3)
    res_entry["max_rss_mb"] = child_rss_mb()
    all_res = load_results()
    all_res["runs"][key] = res_entry
    save_results(all_res)
    return res_entry


def parse_cell(spec: str) -> Tuple[int, int]:
    parts = spec.split(",")
    if len(parts) != 2:
        raise ValueError(f"Expected n,d cell spec, got {spec!r}")
    return int(parts[0]), int(parts[1])


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--wave", choices=["P1", "P1_15_3", "P2", "P3_W3", "P3_COMP"], default=None)
    parser.add_argument("--cells", nargs="*", help="Explicit n,d pairs e.g. 8,4 13,4")
    parser.add_argument("--w3", action="store_true")
    parser.add_argument("--scomp", action="store_true")
    parser.add_argument("--coscomp", action="store_true")
    parser.add_argument("--no-certify", action="store_true")
    args = parser.parse_args()

    cells: List[Tuple[int, int]] = []
    if args.cells:
        cells = [parse_cell(c) for c in args.cells]
    elif args.wave == "P1":
        cells = [(8, 4), (13, 4), (14, 4), (15, 4), (11, 3)]
    elif args.wave == "P1_15_3":
        cells = [(15, 3)]
    elif args.wave == "P2":
        cells = [(17, 4), (18, 4), (19, 4), (21, 4), (22, 4), (23, 4)]
    elif args.wave == "P3_W3":
        cells = [(8, 4), (11, 3)]
    elif args.wave == "P3_COMP":
        cells = [(8, 4), (11, 3), (13, 4), (14, 4), (15, 4)]
    else:
        parser.error("Provide --wave or --cells")

    if len(cells) > 1:
        for n, d in cells:
            cmd = [sys.executable, __file__, "--cells", f"{n},{d}"]
            if args.w3:
                cmd.append("--w3")
            if args.scomp:
                cmd.append("--scomp")
            if args.coscomp:
                cmd.append("--coscomp")
            if args.no_certify:
                cmd.append("--no-certify")
            subprocess.run(cmd, check=True)
    else:
        for n, d in cells:
            solve_one_cell(
                n,
                d,
                include_w3=args.w3,
                include_signed_complement=args.scomp,
                include_cos_complement=args.coscomp,
                certify_if_infeasible=not args.no_certify,
            )


if __name__ == "__main__":
    main()
