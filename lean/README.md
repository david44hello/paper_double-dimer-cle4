# Lean 4 formalization

Lean 4 (`v4.35.0`) proofs of selected finite, algebraic and analytic steps of the paper *Double-Dimer Loops Break the
Smooth-Boundary Barrier From Jagged Hole-Free Shapes to the Sphere*. What is proved, and what is not
formalized, is in [WHAT_TO_READ.md](WHAT_TO_READ.md); each result is mapped to the paper in
[CLAIM_MAP.tsv](CLAIM_MAP.tsv).

- `DoubleDimerCLE4/Defs/Core.lean` — the definitions used by the statements.
- `DoubleDimerCLE4/Paper/Statements.lean` — one theorem per formalized claim, each proved by a proof file.
- `DoubleDimerCLE4/Proofs/` — the proofs.
- `PrintAxioms.lean` — prints the axioms used by each theorem.

## How to verify

With [elan](https://github.com/leanprover/elan) installed, in this folder:

```bash
lake exe cache get
lake build
lake env lean PrintAxioms.lean
```

Every theorem should report only `propext`, `Classical.choice` and `Quot.sound`. To check that the library
proves exactly the statements of `../comparator/Challenge.lean`, follow `../comparator/README.md`. To check the
pinned definitions and statements, run from the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
