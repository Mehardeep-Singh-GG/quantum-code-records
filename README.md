# Circulant Graph States for $\mathrm{AME}(15,8)$ and $\mathrm{AME}(17,8)$: Shift-Inversion Symmetry and Exact Classification

[![Lean 4 & Clean-Room Verification](https://github.com/Mehardeep-Singh-GG/quantum-code-records/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/Mehardeep-Singh-GG/quantum-code-records/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25161359.svg)](https://doi.org/10.5281/zenodo.25161359)

**Authors:** Mehardeep Singh (Shri Chaitanaya Educational Institutions, Chandigarh, India) and Gurarpit Singh (Vivekananda Institute of Professional Studies (VIPS-TC), GGSIPU, Delhi, India)  
**Manuscript:** [`paper/main.pdf`](paper/main.pdf) (14 pages, compiled from [`paper/main.tex`](paper/main.tex))  
**Reading note:** [`paper/reading_note_4pp.pdf`](paper/reading_note_4pp.pdf) (4 pages, compiled from [`paper/reading_note_4pp.tex`](paper/reading_note_4pp.tex), includes a self-contained 43-line Python verifier)

## Overview

Over $\mathbb{F}_8 = \mathbb{F}_2[\alpha]/(\alpha^3 + \alpha + 1)$ (encoded as $a_0 + 2a_1 + 4a_2$), we construct explicit stabilizer absolutely maximally entangled states $\mathrm{AME}(15,8)$ ($[[15,0,8]]_8$) and $\mathrm{AME}(17,8)$ ($[[17,0,9]]_8$, with $n = 2q + 1$) as symmetric zero-diagonal $\mathbb{Z}_n$-circulant graph states, classify all lengths $15 \le n \le 19$ exhaustively, and analyze the exact algebraic structure of the length-$17$ winners.

### Headline Constructions and Exact Classification

| State | Code Parameters | Construction | Balanced Cuts Verified | Formal Proof |
| :--- | :--- | :--- | :--- | :--- |
| $\mathrm{AME}(15, 8)$ | $[[15, 0, 8]]_8$ (45-qubit block graph state) | $\mathbb{Z}_{15}$-circulant $\mathbb{F}_8$-graph state, $g = [1, 1, 6, 7, 2, 0, 0]$ | $6{,}435 / 6{,}435$ ($\operatorname{rank}_{\mathbb{F}_8} = 7$, binary block-cut rank $21$) | Lean 4.16.0 (`Cert_ame_15_8_fq_graph.graph_ame`) |
| $\mathrm{AME}(17, 8)$ | $[[17, 0, 9]]_8$ (51-qubit block graph state, $n = 2q + 1$) | Order-4 multiplier-symmetric $\mathbb{Z}_{17}$-circulant $\mathbb{F}_8$-graph state, $g = [1, 2, 5, 1, 5, 2, 2, 2]$ | $24{,}310 / 24{,}310$ ($\operatorname{rank}_{\mathbb{F}_8} = 8$, binary block-cut rank $24$) | Lean 4.16.0 (`Cert_ame_17_8_fq_graph.graph_ame`) |

Exhaustive classification of symmetric zero-diagonal $\mathbb{Z}_n$-circulant $\mathbb{F}_8$-graph states modulo $G_n = (\mathbb{F}_8^\times \rtimes \operatorname{Gal}(\mathbb{F}_8/\mathbb{F}_2)) \times (\mathbb{Z}_n^\times / \{\pm 1\})$ yields:

- **$n = 15$:** $336$ projectively normalized winners ($2{,}352$ raw rows; $28$ full $G_{15}$-classes of projective size $12$).
- **$n = 17$:** $48$ projectively normalized winners ($336$ raw rows; $4$ full $G_{17}$-classes of projective size $12$, or $12$ multiplier-only classes if Frobenius is omitted), cross-checked by an unpruned scan of all $(8^8 - 1)/7 = 2{,}396{,}745$ normalized half-rows.
- **$n = 16, 18, 19$:** $0$ winners (within symmetric zero-diagonal $\mathbb{Z}_n$-circulant $\mathbb{F}_8$-graph states).

**Algebraic structure at $n = 17$:**

1. **Multiplier-$4$ necessity and Fourier subfield restriction:** Every one of the $48$ normalized length-$17$ winners satisfies $g(4d \bmod 17) = g(d)$, placing it in the $585$-row four-weight family $g[1\dots 8] = (a,b,c,a,c,d,d,b)$. Under the factorization $x^{17} - 1 = (x - 1) f_+(x) f_-(x)$ over $\mathbb{F}_8$, this condition is precisely $\lambda_+, \lambda_- \in \mathbb{F}_{64}$.
2. **Shift-inversion $12$-component partition:** Adjoining the admissible shift-inversion maps $\Phi_s(\Gamma) = (\Gamma + sI)^{-1} - s^{-1}I$ ($s \in \mathbb{F}_8^\times$, $\det(\Gamma + sI) \neq 0$)—which preserve every cut rank by the classical nullity theorem—to scalar renormalization, multipliers, and Frobenius partitions the $585$ rows into $12$ connected components (distinct from the $12$ multiplier-only classes among the $48$ winners).
3. **Exact trace criterion:** Exactly one component (size $48$) succeeds, characterized by
   $$\lambda_+, \lambda_- \in \mathbb{F}_{64} \setminus \mathbb{F}_8, \qquad \operatorname{Tr}_{\mathbb{F}_{64}/\mathbb{F}_8}(\lambda_+^{-1}) = \operatorname{Tr}_{\mathbb{F}_{64}/\mathbb{F}_8}(\lambda_-^{-1}), \qquad \{a,b\} \neq \{c,d\}.$$
   The remaining $11$ components fail: six ($137$ rows) analytically because an eigenvalue lies in $\mathbb{F}_8$, one ($16$ rows) analytically over all characteristic-two fields via explicit weight-$2$ vectors, and four ($96$ rows each) by explicit failing $8$-subsets and nonzero kernel vectors.

### Proof Boundaries

- Cut-rank preservation under $\Phi_s$ is proved via the classical nullity theorem; we do **not** claim local-Clifford equivalence from cut-rank preservation alone.
- Ruling out non-$C_4$ length-$17$ rows relies on the exhaustive C++17 scan of all $2{,}396{,}745$ normalized half-rows; a purely analytic proof remains open.
- The standalone Lean 4.16.0 proofs certify only the two explicit witnesses (via explicit left inverses and dihedral coverage); they do not formalize the converse of the cut-rank criterion, general affine subgroup invariance, the shift-inversion partition, or the $n = 15$--$19$ enumeration.
- Nonexistence at $n = 16, 18, 19$ applies strictly to symmetric zero-diagonal $\mathbb{Z}_n$-circulant $\mathbb{F}_8$-graph states.

## Repository Layout

- `paper/` — Revised 14-page manuscript (`main.tex`, `main.pdf`), 4-page reading note (`reading_note_4pp.tex`, `reading_note_4pp.pdf`), bibliography (`references.bib`), and vector figures (`figures/*.pdf`).
- `scripts/` — Standalone reproducibility suite (`run_all.sh`): pure-Python witness verifier (`verify_witnesses.py`), classification and covariance audit (`audit_classification.py`), C++17 symmetry-reduced classifier for $15 \le n \le 19$ (`enumerate_circulants.cpp`), unpruned length-$17$ scanner (`enumerate_all17.cpp`, `expected_all17.txt`), and full $12$-component shift-inversion verifier (`verify_extended_orbits.py`).
- `certificates/` — Canonical JSON certificates (`ame_15_8_fq_graph.json`, `ame_17_8_fq_graph.json`) with explicit per-orbit inverse witnesses and `SHA256SUMS.txt`.
- `lean/` — Standalone **Lean 4.16.0** verification library (`AmeRecord/`, zero Mathlib dependency, zero `sorry`, zero `native_decide`, zero custom axioms) certifying both witnesses across all balanced cuts.
- `verify/` — Independent Python/C++20 clean-room verification scripts (`cleanroom_verify_fq_graph.py` and auxiliary verifiers).
- `sdp/` — Archived auxiliary SDP/calibration tooling and certificates from the earlier release (not part of the focused manuscript in `paper/`).

## Independent Verification

### 1. Reproducibility Suite (Witnesses, Classification, Unpruned $n=17$ Scan, $12$-Component Partition)

Requires Python 3.9+ and a C++17 compiler (`c++`):

```bash
sh scripts/run_all.sh
```

### 2. Lean 4.16.0 Formal Kernel Verification (Zero Mathlib)

Requires [Lean 4.16.0](https://github.com/leanprover/lean4) (managed automatically via `elan` and `lean/lean-toolchain`):

```bash
cd lean
lake build --wfail
```

All theorems depend only on the standard axioms `[propext, Classical.choice, Quot.sound]`.

### 3. Clean-Room Python Verification (All Cuts + Induced Binary Graph Cross-Check)

```bash
python3 verify/cleanroom_verify_fq_graph.py certificates/ame_15_8_fq_graph.json --binary-crosscheck
python3 verify/cleanroom_verify_fq_graph.py certificates/ame_17_8_fq_graph.json --binary-crosscheck
```

### 4. Certificate Integrity Check

```bash
cd certificates && shasum -a 256 -c SHA256SUMS.txt
```

## Citation

If you use these constructions, proofs, or verification artifacts, please cite the accompanying manuscript (see [`CITATION.cff`](CITATION.cff)):

```bibtex
@misc{singh2026ame,
  author       = {Mehardeep Singh and Gurarpit Singh},
  title        = {Circulant Graph States for $\mathrm{AME}(15,8)$ and $\mathrm{AME}(17,8)$: Shift-Inversion Symmetry and Exact Classification},
  year         = {2026},
  doi          = {10.5281/zenodo.25161359},
  howpublished = {\url{https://github.com/Mehardeep-Singh-GG/quantum-code-records}}
}
```

## License

MIT License (see [`LICENSE`](LICENSE)).
