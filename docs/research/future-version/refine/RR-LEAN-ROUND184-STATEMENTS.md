# Round 184 statements

All in `lean/refine/AspisRR184Realizer.lean`, namespace `AspisRR.Round184`. Model theorems only.

- `indexed_congr` (line 15): `(∀ e ∈ indexedLog σ b K n i, K' e.1 = e.2) → indexedValue σ b K' n i = indexedValue σ b K n i ∧ childGuards σ b K' n i = childGuards σ b K n i`, for every `i`.
- `sample_log_congr` (42): agreement on `sampleLog tape K a` gives `sampleLog tape K' a = sampleLog tape K a`.
- `histories_congr` (59): agreement on `pairLog tape K` gives equal `firstHistory`, `firstTrack`, `nextHistory`, `secondTrack` at `K'` and `K`.
- `salt_at_congr` (107): under the same agreement, `saltAt tape K' b = saltAt tape K b` for every leaf `b`.
- `tree_log_in_pair` (113): for `a : Fin 2`, every entry of the tree log of call `a` is in `pairLog tape K`.
- `semantic_congr` (124): agreement on `semanticLog K x r` gives `semanticLog K' x r = semanticLog K x r`.
- `reference_data_congr` (140): agreement on `pairLog (expand seeds) K` gives `actualRoots seeds K' = actualRoots seeds K`, equal `publicBackground` at the actual roots, and `fullDanger seeds K' labels input ↔ fullDanger seeds K labels input` for every input.
- `reference_realizer_independent` (198): equal honest-pair views at the staged-table completions of `H'` and `H` give `referenceAt coins salt labels post Q W H' = referenceAt coins salt labels post Q W H`.
- `view_reference_eq` (229): `viewReference coins salt labels post Q W (eval (complete t H) (honestPair tape)) = referenceAt coins salt labels post Q W H`.

Axioms: propext, Classical.choice, Quot.sound (`indexed_congr`: propext).
Status: target not yet established.
