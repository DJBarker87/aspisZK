Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: **not proved**. Delivered: obligation 2 of round 184 (freshness marker carried through the domination). `ViewReferenceTarget`, `InterleavedKernelTarget`, the `chargedTerminal` bound and the one-epsilon END substitution are **not delivered**.

# Round 185 record

## Established scope and stopping point

New module `lean/refine/AspisRR185Fresh.lean` (imports `AspisRR184Realizer`, `AspisRR180Join`; no earlier file edited, no premise or earlier theorem changed).

Statement change, stated plainly. Round 183's `ViewReferenceTarget` integrates `viewReference` with no freshness indicator. The trees-first law (`PartialTree.two_tree_law`) holds only on the partial-fresh branch, so the target in its original form cannot be reordered trees-first. The domination was therefore re-proved with an explicit tree-freshness marker `pairMarker` and a new Prop `ViewReferenceFreshTarget` (same shape, integrand `markedViewReference`, which is `viewReference` kept where a realizing completion has fresh trees and 0 elsewhere). Since the marked integrand is at most the unmarked one (the reference is a probability), the new Prop is no stronger than `ViewReferenceTarget`; this inequality is not proved here, and neither Prop is proved or refuted. The old Prop is not edited.

Proved (model theorems, see `RR-LEAN-ROUND185-STATEMENTS.md`):
- `clean_pair_marker`: no Collision on the original full log gives the marker, from round 180 `clean_blocks_fresh`.
- `suffix_zero_of_unmarked`: without the marker the clean suffix mass at the honest-pair view is zero, for every suffix within the first-read budget. The proof builds the suffix continuation oracle `complete (cacheWrites v.1 t) H'`, shows it agrees with the pair log and is a completion of `t` at itself (`cw_complete`), and reuses `clean_pair_marker` at it.
- `terminal_le_fresh_view_reference`: the clean terminal score of the original experiment is at most the honest-pair lazy law of `markedViewReference`, for every suffix within the original Q and W (same premises as round 183).
- `interleaved_kernel_of_fresh_view_target`: `InterleavedKernelTarget` from `ViewReferenceFreshTarget` for every suffix.

## Remaining obligations, in order

3. Trees-first reorder: write the lazy law of the honest pair, restricted to `pairMarker`, as the two-tree product law at the staged table (`cached_eval_transport`, then `PartialTree.two_tree_law`, then round 182's public erasure). The integrand `markedViewReference` is a function of the pair view; its dependence on the view beyond the tree logs (sampler and call reads) must be transported. Not started.
4. `SubUniform` for the label, seed, salt and left-child coordinates on the nested carriers. Not started.
5. `ViewReferenceFreshTarget`, the numerical bound `W*524284/2^256 + Q*2/2^256 + Q*1048574/2^256` for every suffix with the same Q and W as `RR_end_collision_partition`, and the `eps_terminal` substitution. Not started.

No counterexample is claimed.

## Hypotheses

Only those displayed: injective salt vector, first-read budget `Q` (all oracles), distinct-window budget `W`, and for the congruence lemmas agreement of oracles on the honest-pair log. All satisfiable.

## Validation and receipts

Entry revision `0b7cfa169ac7a53c6c6035b9a0381daa039b9d47` (nothing new on `origin/future-version` to merge). Twenty attempts over one new module (`rr-r185-fresh-1` to `-20`); the successful compile is `rr-r185-fresh-20`. Attempts 9 to 12, 14 to 16 and 19 were stopped by a kernel memory-consumption error in one declaration (peak RSS 7170224 KiB, inside the 8 GiB cap, zero swap); it was isolated by bisection to rewriting steps that let the kernel unfold the pair-view terms, and replaced by the generic lemma `cw_complete` over an abstract log. No unchanged compile was repeated. `set_option linter.constructorNameAsVariable false` is used on three declarations because the linter's own traversal times out on their large terms; no heartbeat or memory limit is raised. Only propext, Classical.choice and Quot.sound occur. Receipts: `RR-LEAN-ROUND185-RECEIPTS.json`; path list `RR-LEAN-ROUND185-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Dependency objects reused. Raised limits: none.

| Module | Successful attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR185Fresh.lean` | `rr-r185-fresh-20` | 0 | 0:08.20 | 6230424 | 0 |

The Mac free-space check exceeded 5 GiB before the commit.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
