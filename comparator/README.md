# Comparator configuration

`Challenge.lean` states every result listed in `comparator.json`, with its proof left open. `lake comparator`
checks that the library `DoubleDimerCLE4` proves each of these statements exactly, using only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## How to verify

In a fresh, empty working directory, copy the tracked files of `../lean/` (not a prebuilt `.lake/` folder),
put this folder's files beside them (this folder's `lakefile.toml` replaces the one from `../lean/`), then run:

```bash
lake comparator --config=comparator.json
```

With `--paranoid` added, the exported solution is also checked by Lean's kernel in paranoid mode, Lean4Lean,
the NanoDa bundled with `lake comparator`, con-leche and con-ron.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
