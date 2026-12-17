# Double-Dimer Loops Break the Smooth-Boundary Barrier From Jagged Hole-Free Shapes to the Sphere

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.27` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25315860](https://doi.org/10.5281/zenodo.25315860)  
**Hexagon:** [hexagon:2612.03269](https://hexagonmath.org/2612.03269)

This repository contains the frozen manuscript (`v1.27`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Double-Dimer Loops Break the Smooth-Boundary Barrier From Jagged Hole-Free Shapes to the Sphere*.

## Summary

Superposing two independent uniform Temperleyan domino tilings on the square lattice and deleting doubled edges produces the double-dimer loop ensemble, whose scaling limit Kenyon predicted is the conformal loop ensemble `CLE_4`. Extending the upper half-plane curve scaling limit, we prove that full conformal invariance and curve-topology convergence hold on every bounded simply connected domain under Carathéodory kernel convergence with no boundary regularity assumption, establish global convergence up to the boundary on odd corner-rooted rectangles, aligned rectilinear polygons, strips, and quarter-planes, and prove convergence of the whole-plane maximal-entropy model to the `PSL_2(C)`-invariant law `CLE_4(C_hat)` on the Riemann sphere. Using a self-contained Sylvester-determinant reduction from untwisted discrete Green's functions, we avoid bounded-domain monodromy inverse-Kasteleyn asymptotics and prove joint convergence of the signed loops, rescaled height function, and centered nesting field.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/double_dimer_cle4_v1.27.pdf` | Frozen `v1.27` manuscript PDF (61 pages; 19-page main body) |
| `paper/double_dimer_cle4.tex` | Public LaTeX source for `v1.27` |
| `paper/figures/` | Standalone figure PDFs (`fig1_double_dimer_overview.pdf`, `fig2_sylvester_cuts.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`DoubleDimerCLE4`, `28` unconditional `PROVED` declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file and configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`lean/` & `comparator/` — `28` unconditional `PROVED` declarations, `0` custom axioms):** Selected finite, algebraic, and analytic steps of the proofs are verified in Lean 4 from Lean's three standard axioms alone; Theorems 1–4 themselves remain outside the formalization. We checked the formalization with `lake comparator` and checked the full export separately with `nanoda 0.4.32`. The verified steps include the Kasteleyn sign rule of Lemma 3.2, the Sylvester reduction and Hadamard bounds in the proof of Lemma 3.3, and face elimination, the inverse-column formula given the discrete Green equation, and discrete sine expansion in Appendix A.
- **Crosswalk note for `v1.27`:** Line numbers in [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) reflect the earlier draft; all `28` theorem, lemma, proposition, and Appendix A references match frozen `v1.27`.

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
