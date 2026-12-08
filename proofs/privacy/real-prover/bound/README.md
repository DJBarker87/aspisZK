# Release privacy bound arithmetic (`bound`)

This folder holds the 2 `quick`-environment modules defining and bounding the quantitative release privacy advantage (`releasePrivacyBound`) and its concrete-budget / rounded specializations:

- `Fix31BoundArith.lean` — arithmetic lemmas for the release advantage expression.
- `Fix31RelBound.lean` — release bound definition and numerical specializations (`q = 100`, `n = 1` and `n = 20`).

- **Status**: closed pending the release rebuild.
- **Environment**: `quick` (`build/proofs/selection/SELECTION-QUICK.tsv`).
