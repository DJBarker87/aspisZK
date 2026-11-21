Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: **not proved**. `ViewReferenceTarget`, `InterleavedKernelTarget`, the `chargedTerminal` bound and the one-epsilon END substitution are **not delivered**. Obligation 1 of round 183 (realizer independence of `referenceAt`) is proved.

# Round 184 record

## Established scope and stopping point

New module `lean/refine/AspisRR184Realizer.lean` (imports `AspisRR183Reference`; no earlier file edited, no premise or earlier theorem changed).

`reference_realizer_independent` (`AspisRR184Realizer.lean:198`): for every coins, salt vector, label vector, suffix `post`, budgets `Q W` and two oracles `H H'`, if the honest pair run at the staged-table completions of `H` and `H'` gives the same view (log and both replies), then `referenceAt coins salt labels post Q W H' = referenceAt coins salt labels post Q W H`. There is no premise on the salt vector, the suffix or the budgets.

`view_reference_eq` (`:229`): `viewReference coins salt labels post Q W (eval (complete t H) (honestPair tape)) = referenceAt coins salt labels post Q W H` for every `H`. Round 183's `viewReference` chose a realizing completion with no claim that realizers agree; this theorem shows its value at the honest-pair view of `H` is the reference at `H` itself, so the choice is immaterial.

Supporting statements, all model theorems:

- `indexed_congr` (`:15`): a tree evaluated under `K` has the same node values and the same child-guard list under any `K'` that agrees with `K` on the tree's own read log.
- `sample_log_congr` (`:42`), `histories_congr` (`:59`), `salt_at_congr` (`:107`): if `K'` agrees with `K` on the whole honest-pair log of `K`, the first history, the first track, the second history, the second track and every `saltAt` coincide. This uses round 182's `eval_agrees_on_log`.
- `tree_log_in_pair` (`:113`), `semantic_congr` (`:124`): each tree log is a sublist of the pair log; a semantic transcript is determined by agreement on its own log.
- `reference_data_congr` (`:140`): under that agreement the two actual roots, the public background and the full guard grammar (label windows, seed test, both trees' salt and left-child touches) agree.

The reference reads the oracle only through the roots, the public background and the full guard; the three agree at any two completions with the same view. The proof needs no injectivity of the public input encoding of a root: roots are recovered from the tree log, which is inside the pair log.

## Remaining obligations, in order

2. Freshness marker through the domination (`clean_blocks_fresh`) on the trees-first form: not started. The marker is needed as the `PartialTree.two_tree_law` premise once both trees are sampled before the semantic phases.
3. Trees-first reorder: `cached_eval_transport`, then `two_tree_law` at the installed table and round 182's public erasure (`joint_tree_public_factorization`). With item 1 the integrand of `ViewReferenceTarget` is now `lazyMean` over the honest pair of `referenceAt` at the realizing completion, so the next step is to write that lazy mean as an average over the sampled tree carriers with roots, and to move the reference outside the private means. Not started.
4. `SubUniform` for the label, seed, salt and left-child coordinates; the sample carriers depend on the salt vector, so the kernel must be restated for a monotone additive functional that commutes with `lazyMean`. Not started.
5. `ViewReferenceTarget`, `InterleavedKernelTarget` by `interleaved_kernel_of_view_target`, the numerical bound `W*524284/2^256 + Q*2/2^256 + Q*1048574/2^256` for every suffix with the same Q and W as `RR_end_collision_partition`, and the substitution of `eps_terminal`: not started.

No counterexample is claimed. `ViewReferenceTarget` is neither proved nor refuted.

## Statements and hypothesis audit

All results are model theorems; none is a source-to-model refinement or a composed security theorem. The only hypotheses are those displayed: agreement of an oracle with another on a log (`indexed_congr`, `sample_log_congr`, `histories_congr`, `salt_at_congr`, `semantic_congr`, `reference_data_congr`) and equality of two honest-pair views (`reference_realizer_independent`). The agreement premises are satisfiable (take `K' = K`). `RR-LEAN-ROUND184-STATEMENTS.md` gives the statements with file and line.

## Validation and receipts

The entry revision was `dc96161708ae47b1b8766be09d4b956a03738715`, equal to `origin/future-version` content already merged in round 183 (nothing new to merge). Six attempts over one new module: five changed-source attempts and the final successful compile (`rr-r184-realizer-6`) with a five-declaration axioms audit. No unchanged compile was repeated. Only propext, Classical.choice and Quot.sound occur (`indexed_congr` uses propext alone). All compiles used an 8 GiB cap and zero swap; maximum recorded peak RSS 4508676 KiB. Receipts are in `RR-LEAN-ROUND184-RECEIPTS.json`; the committed path list is `RR-LEAN-ROUND184-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Dependency objects and rounds 177 to 183 evidence were reused. No emitted-code or package-wide replay was run. Raised limits: none.

| Module | Successful attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR184Realizer.lean` | `rr-r184-realizer-6` | 0 | 0:01.63 | 4508676 | 0 |

The Mac free-space check exceeded 5 GiB before the commit.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
