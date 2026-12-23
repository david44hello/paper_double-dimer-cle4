# Double-Dimer Loops Break the Smooth-Boundary Barrier From Jagged Hole-Free Shapes to the Sphere

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/KXXVI.UBCQX  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25549158  
**Zenodo Concept DOI:** [10.5281/zenodo.25315860](https://doi.org/10.5281/zenodo.25315860)  
**Hexagon:** [hexagon:2612.03269](https://hexagonmath.org/2612.03269)

This repository contains the frozen manuscript (`v2`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Double-Dimer Loops Break the Smooth-Boundary Barrier From Jagged Hole-Free Shapes to the Sphere*.

## Summary

Superposing two independent uniform Temperleyan domino tilings on the square lattice and deleting doubled edges produces the double-dimer loop ensemble, whose scaling limit Kenyon predicted is the conformal loop ensemble `CLE_4`. Extending the upper half-plane curve scaling limit, we prove that full conformal invariance and curve-topology convergence hold on every bounded simply connected domain under Carathéodory kernel convergence with no boundary regularity assumption, establish global convergence up to the boundary on odd corner-rooted rectangles, aligned rectilinear polygons, strips, and quarter-planes, and prove convergence of the whole-plane maximal-entropy model to the `PSL_2(C)`-invariant law `CLE_4(C_hat)` on the Riemann sphere. Using a self-contained Sylvester-determinant reduction from untwisted discrete Green's functions, we avoid bounded-domain monodromy inverse-Kasteleyn asymptotics and prove joint convergence of the signed loops, rescaled height function, and centered nesting field.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/double_dimer_cle4_v2.pdf` | Frozen `v2` manuscript PDF (61 pages; 19-page main body) |
| `paper/double_dimer_cle4_v2.tex` | Public LaTeX source for `v2` |
| `paper/figures/` | Standalone figure PDFs (`fig1_double_dimer_overview.pdf`, `fig2_sylvester_cuts.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`DoubleDimerCLE4`, `28` unconditional `PROVED` declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file and configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_double-dimer-cle4/tree/v1.27/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 28 checked statements (the normalizing identities of Section 1.1, the sign rule in Lemma 3.2, the matrices in the remark after Proposition 3.4, and single steps in the proofs of Lemmas 3.3, 4.1, and 4.2, in the proof of Theorem 4, and in Appendix A, stated for general matrices, functions, or vectors, whose hypotheses this paper checks by hand for the double-dimer model, not in Lean) are proved unconditionally using only Lean's three standard axioms. Theorems 1–4, Propositions 2.1, 3.4, 3.6, and 3.7, and Lemmas 2.2, 2.3, 3.1–3.3, 3.5, 3.8, and 4.1–4.3 are not formalized as stated.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

```bash
cd lean
lake build
```

For the comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:12:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
