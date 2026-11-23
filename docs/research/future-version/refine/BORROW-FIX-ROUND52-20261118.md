# Round 52 -- the withdrawal tower over a two-leaf lane; the deposit, failed transaction, withdrawal history is not reached

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND52-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND52-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND52-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND52-20261118-evidence/AXIOMS.md).

## Result

(1) done for lane index 2 (k = 2; not general k): the loader and consistency tower of rounds 19 to 25 is re-proved over a given lane tree whose
`next_leaf_index` is 2, with the three-root root-history page, the withdrawal's page append at slot 3 and the afterstate index 3. The top theorem
`relative_whole_and_consistent52` (AspisWithdrawJointWitness52.lean:41) and the kind-class membership `tx_class52_withdrawalV1`
(AspisWithdrawV1Class52.lean:29, `TxClass45`) compile. Every hash target comes from the POOL-HASH theorems symbolically; no digest, tree or recurrence is evaluated.
(2) not reached: no deposit, failed transaction, withdrawal tuple through `Transactions13`; no vault amount and no deposit or debit sum is evaluated.
Exact stopping point and the four blockers below. (3) not reached.

19 new modules, each compiled once in its final form in a capped slot (receipts in COMPILES.json); earlier attempts that stopped on elaboration errors
are not receipts. `origin/future-version` fetched and merged first. No old file is edited. Largest wall time 1 min 4 s (`AspisWithdrawCoherentWitness52`),
largest peak RSS 6.4 GB, swap 0.

## (1) The tower, module by module

All declarations are in `AspisRefine.BorrowFix52` (namespace-local names shadow the opened round 19 to 25 names), except the page theorems (`AspisRefine.PoolHash52`).

* `AspisWithdrawPageThree52.lean`: `PageImage52` (three retained roots, `filled = 3`), `page_parts52`, `page_roots52`, `page_header52`, `page_read52`,
  `page_image_decodes52` (line 200: the emitted `validate_root_page_bytes` accepts the image with header `filled = 3`, and `read_retained_root` at leaf 2 returns the
  third root), `PageAppend52`, `page_append_three52` (line 230: `root_page_append_one_v1` at a filled-3 page writes bytes 160 to 192 and sets the counter to 4). These
  are `PageImage13`, `page_parts3` .. `page_image_decodes3` (AspisPoolHashPageWire3, PageLoop3, PageDecode3) and `page_append_two12` with one more root.
* `AspisWithdrawPage52.lean`: `Page52 laneBytes prev lane` (roots `ZeroDigest11`, `prev`, `lane.tree.root`), `page_boundary52` (line 24): `page_boundary20` at index 2.
* `AspisWithdrawLaneCounter52.lean`: `LaneCounter52`, `lane_counter52`, `counter_split52`, `lane_counter_image52`: the lane account image with counter word 2.
* `AspisWithdrawWrites52.lean`: `ObsWrites52`, `writes52` (line 25): the four terminal writes, page write at 160 to 192 and counter bytes 3 to 4.
* `AspisWithdrawTailConsistency52.lean`, `AspisWithdrawObsConsistent52.lean`, `AspisWithdrawObservations52.lean`: `ObsTailConsistent52`, `tail_consistent52`, `ObsConsistent52`,
  `obs_consistent52`, `Obs52 prev ...`: the finite observation tables with the round 52 write sites and `some 3#u64`.
* `AspisWithdrawVerify52.lean`: `verify_from_calls52`, `handler_from_stages52` (layout header with `filled = 3`).
* `AspisWithdrawAntecedent52.lean`: `antecedent_from_source52` (lane counter 2, `SamePageEntry10 .. 2`, `WithdrawAntecedent18 .. 2`).
* `AspisWithdrawLoad52.lean`: `load_relative52` (line 22): `load_relative22` over a given tree (`empty`, `tree`, `emptyOk`, `indexTwo`, `canonical`, `nodes`, `shape`) instead of `initial_tree19`.
* `AspisWithdrawRelativePrefix52.lean`: `relative_prefix52` (line 22): `relative_prefix22` with `page_boundary52`, `layout_from_page47` and `load_relative52`.
* `AspisWithdrawValues52.lean`: `continuation_values52` (line 22): old index 2, result index 3, from `withdrawal_result_validation47` (round 47) and the proved POOL-HASH
  targets `next_lane4`, `authenticated_lane4`, `result_encoding4`, `terminal_result_codec4`; the index-1 `WithdrawalResultValidationGoal22` is not used.
* `AspisWithdrawComplete52.lean`: `Completed52`, `complete_observed52` (line 51).
* `AspisWithdrawCoherentWitness52.lean`: `relative_coherent52` (line 28; one per-declaration `set_option maxHeartbeats 800000 in`, the value of its round 25 counterpart, reason in the comment above it).
* `AspisWithdrawJointWitness52.lean`: `CompletedFull52`, `relative_whole_and_consistent52` (line 41).
* `AspisWithdrawKind52.lean`: `withdraw_class52` (line 26): `withdraw_class46` with the antecedent's lane counter `n` a parameter. `AspisWithdrawV1Class52.lean`: `tx_class52_withdrawalV1`.
* `AspisTwoLeafTree52.lean`: `two_leaf_tree52` (line 18): the tree premises are jointly satisfiable: there are `empty`, a first-append tree `old` and a tree `next` after one more append with
  `next.next_leaf_index = 2#u64`, canonical root and frontier, `FrontierShape12`, and `validate_with_empty_roots next empty = ok (Ok ())` (from `append_coherent3`).

What the top theorem states. Before (round 25, `relative_whole_and_consistent25`): the lane tree is the internal first-append tree, `inputs.lane.tree.next_leaf_index = 1#u64`, the page has two
roots and `filled = 2`, the afterstate index is `2#u64`, the page write is at 128 to 160. After: the tree, a previous retained root `prev` and their canonicality are parameters; the conclusion has
`inputs.lane.tree = tree`, `next_leaf_index = 2#u64`, afterstate index `3#u64`, the page `Page52 (bytes 2) prev inputs.lane` (three roots), the write at 160 to 192, and the antecedent with lane counter 2.
This is a sibling theorem for index 2, not a generalisation of the index 1 theorem; the round 25 tower is unchanged and still serves the index 1 lane. All other premises are those of round 25
(PREMISES.md); none is removed. Its scope is the same as the round 25 theorem: a relative witness for the emitted Pool code (images, observation tables, Layer 1 antecedent), conditional on the carried-cell
and clone rows and the observation set; it is not a security theorem, and it identifies no deposit state with its pre-images.

Index: k = 2 only. A general k needs the page decode for `filled = k + 1`, the append at slot `k + 1` and `CandidateCAt21` at `k + 1`; the proofs above are written for the constants 2 and 3.

## (2) Where the history stops

The tower above is the withdrawal half. The history needs the deposit's post-state to be the withdrawal's pre-state (`Transactions13` links the `before` and `after` states of consecutive transactions
as functions on all keys). Four things stand between this round and that tuple.

1. The deposit witness hides the shapes it needs. `relative_whole_and_consistent23` (and `history_deposit_witness45`) existentially quantify `laneImage`, `pageImage`, `rootBytes` and `inputs`, and the
   conclusion says nothing about them except `inputs.master = MasterValue12 ..`. The lane image the deposit writes, the page it leaves and the tree it appends are produced inside `load_relative14` and `select_relative14`
   and are not exposed, so nothing in the statements identifies them with `laneBytes3 .. tree`, `Page52 .. prev ..` and the tree of `load_relative52`. Exposing them means restating the round 13 to 23
   deposit chain with the shape equations in its existentials (eight wrapper modules and the two producers); it was not started.
2. Lane routing depends on a hash output. The withdrawal witness reads the lane of `pool_v1_pair_forest_output_lane_v1 ZeroDigest11`, which is lane 0 (`output_lane_zero52`, AspisLaneRouting52.lean:47,
   proved without a hash). The deposit appends its note commitment to the lane `pool_v1_pair_forest_deposit_lane_v1 commitment`, the same emitted function (`lane_first_byte52`), i.e. the low three bits of the
   first byte of a Poseidon2 output. `deposit_lane_cases52` (line 52) is the exact dichotomy: the deposit lane is 0, in which case the withdrawal reads the lane the deposit wrote (index 2, this round's tower), or it is another lane,
   in which case the two transactions touch different lane accounts and the withdrawal's lane keeps index 1 (the round 25 tower). A history theorem can therefore be stated and proved by cases without evaluating the hash, but the two
   cases need different world constructions; the claim "a withdrawal of that deposited note from the two-leaf lane" holds only in the first case, which is not decided here. `shared_lane_conflict46` is unchanged and is the reason the
   first case needed this round's tower.
3. The sequence theorem's class is `TxClass51`; the deposit (ExistingSamePage) and the withdrawal have kind-class witnesses only in `TxClass45` (`tx_class45_existing`, `tx_class46_withdrawalV1`, and now `tx_class52_withdrawalV1`).
   Only FreshGenesis with a program-owned page has a `TxClass51` witness (`tx_class51_genesisOwned`). The other Pool kinds need the per-call row F instance at their constructed `exec` and the `tag12Packs47` clause, as in
   `owned_shape51`; not started for these two.
4. World agreement. The withdrawal's pre-state is the 17-account overlay `EntryWorld22 a cells lamports rest`; it must equal the deposit's post-state, after the failed transaction's fee rollback, at every one of the 17 keys
   (data, owner, lamports, executable). The vault amounts at the four boundaries (the deposit witness moves one unit into the vault, the withdrawal witness moves one unit out) are consistent as images, but the equality
   has not been proved for any key.

No hypothesis was added for (2); nothing is conditional on an unevaluated hash fact. The theorem for the history is not stated.

## (3) Kind-class witnesses

Not reached. The two Pool kinds with the lane tower now available (ExistingSamePage deposit, withdrawal) are the ones named in blocker 3.

## Hypotheses of this round, with classes

PREMISES.md (full table). New: `prev`, `prevCanonical`, `empty`, `tree`, `emptyOk`, `indexTwo`, `treeRoot`, `treeNodes`, `treeShape` (DOMAIN; `two_leaf_tree52` shows them satisfiable). Retained unchanged: every
premise of `relative_whole_and_consistent25` and `tx_class46_withdrawalV1` (ADOPTED rows A, B, C, E, the System-constant row; DOMAIN account separation and nonzero registry delay; CONDITIONAL carried-cell, clone and observation antecedents).
Raised limit: one `set_option maxHeartbeats 800000 in` on `relative_coherent52`, copied from its round 25 counterpart with its reason.

## Not covered

The deposit, failed transaction, withdrawal tuple and everything downstream of it (the `Transactions13` threading, `sequence_solvency51` on a history with a deposit and a withdrawal, the vault amounts and the deposit and
debit sums); `TxClass51` for the two kinds; the V2 registry branch at index 2 (the round 37 modules are not re-proved); general k; the physical instantiation of `exec`, `Raw6`, `execLink46`; the frozen-vault and
other adopted rows as in round 51; the proof verifier's soundness; release artifacts.

## Validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). 19 new Lean modules, each compiled once in its final form on the build host in a capped
slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0, `-j1 -M7000`); receipts in COMPILES.json; `#print axioms` for every new theorem in AXIOMS.md (only `propext`, `Classical.choice`, `Quot.sound` and pinned emitted
declarations). No old module was recompiled. One compiled `decide +kernel` over a 32-byte zero image (`first_byte_zero52`).

## Handoff

Established: `page_image_decodes52`, `page_append_three52`, `page_boundary52`, `writes52`, `lane_counter_image52`, `tail_consistent52`, `obs_consistent52`, `verify_from_calls52`, `handler_from_stages52`,
`antecedent_from_source52`, `load_relative52`, `relative_prefix52`, `continuation_values52`, `complete_observed52`, `relative_coherent52`, `relative_whole_and_consistent52`, `withdraw_class52`,
`tx_class52_withdrawalV1`, `two_leaf_tree52`, `output_lane_zero52`, `deposit_lane_cases52`. Remaining blockers: the four above. Next deliverable: a deposit witness whose conclusion exposes
`laneImage`, `inputs.next_lane_image`, `pageImage`, `rootBytes` and the tree (blocker 1), then the by-cases world construction (blockers 2 and 4), then `TxClass51` for the two kinds (blocker 3).

landing check exits 0.

Status: target not yet established.
