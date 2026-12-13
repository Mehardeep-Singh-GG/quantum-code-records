# Characteristic-Two Graph States Beyond $n=2q$, Algebraic Obstructions, and Level-2 Terwilliger Semidefinite Bounds for Absolutely Maximally Entangled States

[![Lean 4 & Clean-Room Verification](https://github.com/Mehardeep-Singh-GG/quantum-code-records/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/Mehardeep-Singh-GG/quantum-code-records/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25161359.svg)](https://doi.org/10.5281/zenodo.25161359)

**Authors:** Mehardeep Singh (Shri Chaitanaya Educational Institutions, Chandigarh) and Gurarpit Singh (VIPS IPU Delhi)  
**Manuscript:** [`paper/main.pdf`](paper/main.pdf) (26 pages, compiled from [`paper/main.tex`](paper/main.tex))

## Overview

This repository contains the manuscript, machine-checkable certificates, standalone **Lean 4.16.0** formal verification proofs (zero `sorry`, zero `native_decide`, zero custom axioms, zero Mathlib dependency), independent Python/C++20 verification scripts, and Level-2 Terwilliger semidefinite programming (SDP) benchmarks accompanying the paper:

> **Characteristic-Two Graph States Beyond $n=2q$, Algebraic Obstructions, and Level-2 Terwilliger Semidefinite Bounds for Absolutely Maximally Entangled States**

### Headline Verified Constructions

| State | Code Parameters | Construction | Balanced Cuts Verified | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| $\mathrm{AME}(15, 8)$ | $[[15, 0, 8]]_8$ (45-qubit graph state) | $\mathbb{Z}_{15}$-circulant $\mathbb{F}_8$-graph state, $g = [1, 1, 6, 7, 2, 0, 0]$ over $\mathbb{F}_2[x]/(x^3+x+1)$ | $6{,}435 / 6{,}435$ ($\operatorname{rank}_{\mathbb{F}_8} = 7$, binary $\operatorname{rank}_{\mathbb{F}_2} = 21$) | Lean 4.16.0 (`Cert_ame_15_8_fq_graph.graph_ame`) |
| $\mathrm{AME}(17, 8)$ | $[[17, 0, 9]]_8$ (51-qubit graph state, $n = 2q + 1 > 2q$) | Order-4 multiplier-symmetric $\mathbb{Z}_{17}$-circulant $\mathbb{F}_8$-graph state, $g = [1, 2, 5, 1, 5, 2, 2, 2]$ | $24{,}310 / 24{,}310$ ($\operatorname{rank}_{\mathbb{F}_8} = 8$, binary $\operatorname{rank}_{\mathbb{F}_2} = 24$) | Lean 4.16.0 (`Cert_ame_17_8_fq_graph.graph_ame`) |

Both constructions resolve previously open entries on Huber & Wyderka's *Table of Absolutely Maximally Entangled States*, with $\mathrm{AME}(17, 8)$ exceeding the $n = 2q$ boundary for an even prime power.

## Repository Layout

- `paper/` — Complete LaTeX source (`main.tex`, `references.bib`), vector figures (`figures/*.pdf`), and compiled manuscript (`main.pdf`).
- `certificates/` — Canonical JSON certificates (`ame_15_8_fq_graph.json`, `ame_17_8_fq_graph.json`) with explicit per-orbit inverse witnesses and `SHA256SUMS.txt`.
- `lean/` — Standalone **Lean 4.16.0** verification library (`AmeRecord/`) proving the characteristic-2 and odd-characteristic $\mathbb{F}_q$-graph-state AME criterion, circulant shift invariance, and kernel-checking all $6{,}435$ cuts of $\mathrm{AME}(15, 8)$ and all $24{,}310$ cuts of $\mathrm{AME}(17, 8)$ via `kernel_rfl`.
- `verify/` — Independent Python and C++20 verification scripts (`cleanroom_verify_fq_graph.py`, `cleanroom_verify_sdp.py`, `cleanroom_verify_mds.py`, `cleanroom_verify_mixed_phase.py`).
- `sdp/` — Level-2 Terwilliger / $W^{(3)}$ / partial-transpose SDP builder (`terwilliger_builder.py`), exact rational `LDL^T` polisher (`polish_and_certify.py`), C++20 interior-point solver (`sdp_ipm.cpp`), calibration certificates (`calibration_certs/`), and production feasibility atlas (`production_results.json`).

## Independent Verification

### 1. Lean 4.16.0 Formal Kernel Verification (Zero Mathlib)

Requires [Lean 4.16.0](https://github.com/leanprover/lean4) (managed automatically via `elan` and `lean/lean-toolchain`):

```bash
cd lean
lake build --wfail
```

This compiles all 14 targets in ~1 minute with zero warnings, zero `sorry`, zero `native_decide`, and zero custom axioms (`#print axioms` depends only on `[propext, Classical.choice, Quot.sound]`).

### 2. Independent Python Verification (All Cuts + Induced Binary Graph Cross-Check)

Requires Python 3.9+:

```bash
python3 verify/cleanroom_verify_fq_graph.py certificates/ame_15_8_fq_graph.json --binary-crosscheck
python3 verify/cleanroom_verify_fq_graph.py certificates/ame_17_8_fq_graph.json --binary-crosscheck
```

### 3. Certificate Integrity Check

```bash
cd certificates && shasum -a 256 -c SHA256SUMS.txt
```

## Citation

If you use these constructions, proofs, or verification artifacts, please cite the accompanying paper (see [`CITATION.cff`](CITATION.cff)):

```bibtex
@misc{singh2026ame,
  author       = {Mehardeep Singh and Gurarpit Singh},
  title        = {Characteristic-Two Graph States Beyond $n=2q$, Algebraic Obstructions, and Level-2 Terwilliger Semidefinite Bounds for Absolutely Maximally Entangled States},
  year         = {2026},
  doi          = {10.5281/zenodo.25161359},
  howpublished = {\url{https://github.com/Mehardeep-Singh-GG/quantum-code-records}}
}
```

## License

MIT License (see [`LICENSE`](LICENSE)).
