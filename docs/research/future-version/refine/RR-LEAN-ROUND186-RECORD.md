Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse` (the collision-partition form `Round170.RR_end_collision_partition` and its round-171 fixture instance are the theorems the new terminal bound is substituted into).
Terminal-arm target: **proved at the round-168 fixture-campaign scope for every public suffix `endSuffix f D`, conditional on one named budget premise** (the distinct-window budget `W` of the suffix's own log, premise `windows`; not discharged). `ViewReferenceFreshTarget` and `InterleavedKernelTarget` are proved outright, with no premise and with accepted axioms only. `OutsideTarget` is out of scope and remains the one epsilon in the substituted END theorem.

# Round 186 record

## Established scope

Eight new modules and one audit module under `lean/refine/` (`AspisRR186Trees`, `Reorder`, `First`, `Full`, `Kernel`, `Target`, `Closure`, `End`, `Audit`). No earlier file is edited; no premise or earlier theorem is changed. Items 3 to 5 of the round-183 list are closed at model scope. Statements with file and line: `RR-LEAN-ROUND186-STATEMENTS.md`.

Item 3, trees-first reorder.
- `honest_score_eq` (Reorder): at every completion `K = complete t H` of the staged table, `markedViewReference` at the honest-pair view equals a score of the trees-first program's view (two sampled trees, then the public prefix with the two roots as its only parameters). The score is written on the two tree logs, the roots and the public log, through `childValsT` (left-child values read off a postorder log) and the explicit danger grammar `dangerL`; `danger_eq` identifies it with round 181's `fullDanger`, using `child_guards_log` (the K-level child-guard list is `childValsT` of the indexed log) and `salt_guards_eq` (the salts at the tree leaves are the salt-vector coordinates).
- `trees_first` and `trees_first_samples` (First): `cached_eval_transport`, `lazy_bind`, `PartialTree.two_tree_law` (through `fixed_pair_product`) and round 182's public erasure give the marked honest-pair law as a product mean over the two tree samples on the partial-fresh branch.

Item 4, coordinate marginals. The nested carriers (sample types depend on the salt vector and eligible labels) are replaced by a non-dependent carrier `FullTree` with a pushforward `projS` and `mean_proj` (the mean over `Samples` equals the mean over `FullTree` composed with `projS`). On it, measure-preserving maps `MP` and uniform coordinates `Uni` give: `uni_seed`, `uni_saltList`, `child_pos_uniform` (every left-child position is a uniform label or tree-cell coordinate; installed eligible leaves are label coordinates, by `staged_leaf_get`), `guards_pos_uniform` (all 1,048,574 guard positions), and `kernel_X`: the three-term estimate `W*524284/2^256 + Q*2/2^256 + Q*1048574/2^256` on the explicit carrier for any suffix program and any base cache, from round 183's `abstract_budget_reference_three_term` with `SubUniform` supplied for the label, seed, salt and left-child coordinates. The injective-salt indicator is kept as `good`.

Item 5.
- `view_reference_fresh_target` (Closure): for every suffix `post` and all `W Q`, round 185's `ViewReferenceFreshTarget post W Q` (statement unchanged). Proof: `target_eq_MF` rewrites the target as the sample-level form `MF`; `assembly` applies round 182's `joint_tree_public_factorization` (roots and public cache outside the private mean), converts the dependent children means to the non-dependent carrier (`mean_children`), dominates each point by `absScore` (`score_le_abs`, using `danger_pack_iff`; the freshness indicator is dropped as a probability factor), and applies `kernel_X` (`inner_bound`).
- `interleaved_kernel` (Closure): `InterleavedKernelTarget O iv W Q` for all `O iv W Q`, by `interleaved_kernel_of_fresh_view_target`.
- `terminal_mass_bound` (End): for every `f`, `D`, `iv` and every `W` with the window premise, `averageMass (campaign coins f D) (chargedTerminal D iv Fixed.Q) <= threeTerm W Fixed.Q`, from `average_terminal_product_domination`, `clean_average_product` and `interleaved_kernel`; the query budget is discharged by `end_program_budget`.
- `round186_END` and `average_END_terminal_substituted` (End): round 171's collision-partition END instance with the terminal charge left as the exact terminal mass per tape, then averaged over the honest coins with that mass replaced by `threeTerm W Fixed.Q`. Premises: the window budget `W` of the fixture suffix `endSuffix (acceptedInput D) D`, and `OutsideTarget` per tape (one epsilon, `eps_outside`).

Landing lead's checks. Three terms, no fourth: `threeTerm W Q` is labels `W*524284`, seeds `Q*2`, touches `Q*1048574`, each over `2^256`. Collision stays inside the original clean score; the one collision charge is the existing `collisionEps` in the END theorem, and neither seed nor touch is charged inside it. The suffix is universally quantified (`post` in `view_reference_fresh_target`, `f D iv` in `terminal_mass_bound`). Q is the campaign's `Round168.Fixed.Q`. `RR_end_collision_partition` has no window parameter: `W` enters only through the terminal estimate, as the premise `windows` (`Round178.distinctW` of the captured suffix log at every oracle and coin). A proof of that budget for the actual verifier reads is **not** supplied here.

## What is not claimed

- The window budget `W` of `endSuffix` is a premise, not a theorem. Round 168's fixture gate bound is not used.
- Scope is the round-168 fixture campaign family (two honest calls then `endSuffix f D`, average over honest coins and salts). It is not the real program and not an arbitrary adversary's interleaving of calls and queries; the arbitrary-adversary generalization remains a separate obligation.
- `OutsideTarget`, `FreshKS` (which stays as the existing term in the END statement) and the real-program attachments are out of scope. No bit figure is claimed.
- No counterexample was found; `ViewReferenceFreshTarget` is true as worded.

## Hypotheses

`view_reference_fresh_target`, `interleaved_kernel`: none. `terminal_mass_bound`: the window premise. `average_END_terminal_substituted`: the window premise and `OutsideTarget` per tape. Internal lemmas carry only structural hypotheses (`good : Injective salt`, leaf-index bounds, `internal tree = 262143`); all are satisfied by `perfect 18 0` (`perfect18_node`, `perfect18_internal`, `perfect18_leaves`).

## Validation and receipts

Entry revision `81bf287cc36ae`; the lane branch was then brought to `origin/future-version` (fast-forward, no Lean file changed). Every module compiled once as its last attempt in the X20 environment from the sources committed here (hashes in the receipts), with `lean -j1 -M7000 -DElab.async=false`, dependency objects reused, one capped scope at a time (8 GiB max, 6 GiB high, no swap). Earlier attempts of a module were failed or exploratory; no unchanged compile was repeated, and no failed attempt was rerun unchanged. Receipts: `RR-LEAN-ROUND186-RECEIPTS.json`; path list `RR-LEAN-ROUND186-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Only propext, Classical.choice and Quot.sound occur (21 audited declarations, `AspisRR186Audit.lean`). Raised limits: none.

| Module | Successful attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR186Trees.lean` | `rr-r186-trees-3` | 0 | 0:01.65 | 4501812 | 0 |
| `AspisRR186Reorder.lean` | `rr-r186-reorder-4` | 0 | 0:26.11 | 5373488 | 0 |
| `AspisRR186First.lean` | `rr-r186-first-3` | 0 | 0:01.87 | 4570940 | 0 |
| `AspisRR186Full.lean` | `rr-r186-full-11` | 0 | 0:02.02 | 4518280 | 0 |
| `AspisRR186Kernel.lean` | `rr-r186-kernel-13` | 0 | 0:01.84 | 4522916 | 0 |
| `AspisRR186Target.lean` | `rr-r186-target-6` | 0 | 0:01.68 | 4509456 | 0 |
| `AspisRR186Closure.lean` | `rr-r186-closure-7` | 0 | 0:01.78 | 4521420 | 0 |
| `AspisRR186End.lean` | `rr-r186-end-3` | 0 | 0:01.57 | 4511456 | 0 |
| `AspisRR186Audit.lean` | `rr-r186-audit-1` | 0 | 0:01.43 | 4479720 | 0 |

Two kernel-level failures on the way, both fixed by changing the proof: a kernel recursion-depth error from `Nat.sub` on literal offsets in `guards_pos_uniform` (replaced by offset-form `nth_append_add`), and elaboration blow-up from unfolding `perfect 18 0` inside dependent sample types (replaced by stating the assembly for a variable tree shape with `perfect 18 0 = node l r` as a separate equation). The Mac free-space check exceeded 5 GiB before the commit.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
