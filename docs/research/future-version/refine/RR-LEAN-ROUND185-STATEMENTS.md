# Round 185 statements

All in `lean/refine/AspisRR185Fresh.lean`, namespace `AspisRR.Round185`. Model theorems only.

- `pairMarker coins salt labels K` (143): `PartialFresh t t (pairTreeLog tape K)` with `t = stagedTable coins salt labels`: both honest trees' logs are chronologically fresh at the staged table (installed leaves are hits). This is the premise form of `PartialTree.two_tree_law`.
- `clean_pair_marker` (207): if the original clean-branch condition `not Coll iv Q (eval (complete t H) (phaseProgram ... capture suffix))` holds, with `good : Injective salt` and the first-read budget `Q`, then `pairMarker` at `complete t H`. Uses round 180 `clean_blocks_fresh`, `staged_tree_eval`, and `fresh_two` (123).
- `pair_marker_congr` (188), `pair_tree_log_congr` (174): the marker depends on `K` only through the honest-pair log.
- `pairFresh` (242), `markedViewReference` (250): round 183 `viewReference` kept where some completion realizing the view has the marker, else 0. `pair_fresh_iff` (256): at the view of `H`, `pairFresh` iff `pairMarker` at `complete t H`.
- `suffix_zero_of_unmarked` (271): if the marker fails at `complete t H`, the clean suffix mass after the honest-pair view of `H` is zero, for every suffix within the first-read budget.
- `terminal_le_fresh_view_reference` (339): the same statement as round 183 `terminal_le_view_reference` with `markedViewReference` in place of `viewReference`; same premises (injective salt, first-read budget `Q`, distinct-window budget `W`).
- `ViewReferenceFreshTarget post W Q` (386): `ViewReferenceTarget` with the marked integrand; a Prop, assumed nowhere.
- `interleaved_kernel_of_fresh_view_target` (396): `InterleavedKernelTarget O iv W Q` from `ViewReferenceFreshTarget post W Q` for every suffix.

Axioms: propext, Classical.choice, Quot.sound.
Status: target not yet established.
