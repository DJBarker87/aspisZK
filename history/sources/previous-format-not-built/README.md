Record, nothing proved. Sources kept as files only: previous format, not built.

A file here is not in `artefact/selection/SELECTION.tsv`, was not compiled in the unified build, and is not evidence for any claim of this artefact. It is kept so that a counterexample or a failed approach stays findable.

| File | Module | Source of the bytes | sha256 | Why it is not built |
|---|---|---|---|---|
| RWireCounterexamples.lean | RWireCounterexamples | `docs/research/100bit-spend-path-20261013/lean/RWireCounterexamples.lean` at commit 47a33a7680e | cf6249ae5d1a69741e9e14990508bbfdeb17b8cc6d4d0fc1b817533fd196689a | It imports about thirty modules of the previous privacy inputs (the R1 adapter, serializer and withdrawal-validation emissions and their bridges), which are outside the unified privacy environment and do not compile in one tree with the soundness sources. |
