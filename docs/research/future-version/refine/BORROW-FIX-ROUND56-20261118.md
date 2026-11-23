# Round 56 -- the withdrawal tower with separate digests and a free destination owner field; the Merkle membership of the deposited leaf and the note link; history56 with `cross` weakened; general amounts not reached

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND56-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND56-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND56-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND56-20261118-evidence/AXIOMS.md).

## Result

(1) done. The withdrawal tower is restated with separate parameters: anchor root `anr`, nullifier digest `nul`, change commitment `chg`, checkpoint root `ckr`, result root `rtr`, first retained root `p0`, and the owner field `o` of the destination token account
image (with the key `ownerKey` the emitted parser builds from it). Top theorem `tx_class56_withdrawalV1` (AspisWithdrawV1Class56.lean:29), class `TxClass51`. The one equality between the digests that the tower needs is `ckr = anr` (`hg`).
(2) done. `leaf_membership56` (AspisTreeMembershipTop56.lean:19): the authentication path of the appended leaf digest in the appended tree, from the emitted `append_one_to_validated_with_empty_roots`; the note link (anchor root = `next.root`, the
path of the deposited leaf digest to it) is a conjunct of `history56`.
(3) done. `history56` (AspisHistoryTop56.lean:44): `history55` over the new tower, with the anchor at `next.root`, the membership conjunct, and `cross` weakened so that the withdrawal may pay out to the deposit's source token account.
(4) not reached: the images of both witnesses still use the literal amounts `0` and `1` (`TokenImage10 .. 0#u8`, `.. 1#u8`); nothing was changed.

17 new modules, each compiled once in its final form in a capped slot (receipts in COMPILES.json); `origin/future-version` merged first (fast-forward). No old file is edited. Largest wall time 34.8 s (`AspisWithdrawCoherentWitness56`), largest peak RSS 6.9 GB resident
(the cgroup peak, at most 2.4 GB, is in each receipt), swap 0.

## Which round 53 conjuncts needed equalities to `z`, and why

Read from the emitted Pool code (the roles, then the comparisons):
* `anr` is `public.anchor_root`. `validate_pair_forest_request_accounts_v1` compares it with the checkpoint's `global_root`; `validate_pool_v1_pair_forest_terminal_statement_v1` compares it with `common.historical_global_anchor`, which `terminal_common_box_v1` reads
  from the checkpoint. The Pool does not compare it with any retained root of the page.
* `nul` is `public.nullifier`. The lane is `pool_v1_pair_forest_output_lane_v1 nul` (`OutputLaneMismatch`; `request_accounts56` takes `laneOk` for `nul`), and `nul` is the result's nullifier, the marker's nullifier and the marker hash input.
  Correction of the round 55 wording: the lane is routed by the nullifier digest, not by the change commitment.
* `chg` is `public.change_commitment`: encoded and checked canonical, nothing else.
* `ckr` is the checkpoint's `global_root`; the marker's `retained_anchor_root` and the common value's `historical_global_anchor` are read from it (`MarkerPlain56 ckr nul`, `Common56 ckr`).
* `rtr` is the afterstate's `next_root` of the result; `p0` appears only in the page image.

Equalities needed: only `ckr = anr`, in `request_accounts56` and `withdrawal_result_validation56` (both take `hg`; it is a premise of every theorem above them, because both comparisons are in the emitted code). The other equalities of round 53 (`anr = nul = chg = rtr = p0 = ckr = z`) were
an artifact of the single parameter: no module of the tower uses them. Canonicality of `anr`, `nul`, `chg` is used for the request encoding (`PublicDomain18`), of `ckr` for the checkpoint encoding, of `rtr` for the afterstate, of `nul` for the lane routing and the marker (`nm_canonical53`), of `p0` for the page image.
The owner field: `withdrawal_delta56` (AspisWithdrawOwner56.lean:67) shows the emitted `validate_exact_withdrawal_delta_v1` parses the destination copy and compares its mint and amount, not its owner field, so `settle56` and `token_plan56` take any `ownerKey` with `new_from_array o = ok ownerKey`.

## (1) The tower, module by module (all in `AspisRefine.BorrowFix56`)

* `AspisWithdrawOwner56.lean`: `WithdrawalValue56 anr nul chg`, `CheckpointValue56 ckr`, `MarkerPlain56 ckr nul`, `PrefixImages56 .. o` (`PrefixImages21` with the image at index 13 using `Head14 (bytes 11) o`), `ObsTokenPlan56`; `withdrawal_delta56` (:67), `settle56` (:91), `token_plan56` (:128): round 21 proofs with `ownerKey` in place of `(a 13).key`.
* `AspisWithdrawBase56.lean`: `checkpoint_request_bindings56` (:18, takes `hg`), `marker_valid56` (:33), `ObsPrepare56` (:47). `AspisWithdrawLoad56.lean`: `request_accounts56` (:25), `load_relative56` (:73; the round 54 form with the two extra conjuncts).
* `AspisWithdrawRelativePrefix56.lean`: `relative_prefix56` (:24). `AspisWithdrawGeneral56.lean`: `ResultValue56 nul rtr`, `Common56 ckr`, `withdrawal_result_validation56` (:29). `AspisWithdrawValues56.lean`: `continuation_values56` (:18).
* `AspisWithdrawObservations56.lean`: `Obs56 nul p0 prev .. o ..` (:21). `AspisWithdrawComplete56.lean`: `Completed56` (:25, `Completed52` with `o`), `complete_observed56` (:49).
* `AspisWithdrawCoherentWitness56.lean`: `relative_coherent56` (:30). `AspisWithdrawJointWitness56.lean`: `CompletedFull56`, `relative_whole_and_consistent56` (:43). `AspisWithdrawV1Class56.lean`: `tx_class56_withdrawalV1` (:29).
* Reused unchanged from round 53 because they mention the digest only as a first retained root or as the nullifier: `Page53`, `page_boundary53` (read with `p0`), `nm_canonical53`, `ObsMarker53`, `ObsPrefixConsistent53`, `prefix_consistent53`, `ObsConsistent53`, `obs_consistent53` (read with `nul`), `lane_digest53`, `lane_routing53`,
  `withdraw_class53` (generic in the two token-image heads), the round 25 to 52 modules below them.

What the top theorem states: `tx_class54_withdrawalV1` with `WithdrawalValue53 z`, `CheckpointValue53 z`, `MarkerPlain53 z`, `Obs53 z`, `Completed52` replaced by `WithdrawalValue56 anr nul chg`, `CheckpointValue56 ckr`, `MarkerPlain56 ckr nul`, `Obs56`, `Completed56`, and the lane equation
`pool_v1_pair_forest_output_lane_v1 nul = ok (Ok inputs.lane.lane_id)`. Added hypotheses: the six digests with their canonicality, `hg`, `o`, `ownerKey`, `ownerCtor`. Scope as in round 53/54: a relative witness for the emitted Pool code, conditional on the adopted rows and the observation set; not a security theorem.

## (2) Merkle membership and the note link (all in `AspisRefine.PoolHash56`)

* `Climb56 empty k x r` (AspisTreeMembershipClimb56.lean:19): from level `k` with node `x`, hash with the emitted `pool_v1_tree_parent` against `empty[k], .., empty[19]` (node on the left) to `r`. `rec_zero_body56` (:30) and `rec_one_body56` (:52) are the two non-empty-chain bodies of the emitted
  `reconstruct_nonfull_root_from_level_loop` (the round 3 file proves only the body at an empty-root node); `rec_loop_climb56` (:80): the loop run from level `k` over zero bits returns an `r` with `Climb56` (all hashes succeed by `tree_parent_success`).
* `reconstruct_two56` (AspisTreeMembership56.lean:14): the emitted reconstruction at index 2 from level 1 returns `r` with `Climb56 empty 1 c1 r`, where `c1` is the frontier's level-1 entry.
* `leaf_membership56` (AspisTreeMembershipTop56.lean:19): for a tree `⟨1#u64, oldRoot, frontier⟩`, canonical `leaf`, `frontier`, `empty`, and a successful emitted append giving `(next, append)`: `next.next_leaf_index = 2` and there is `c` with
  `pool_v1_tree_parent frontier.val[0] leaf = ok c` and `Climb56 empty 1 c next.root`. The authentication path of `leaf` in `next` is: left sibling the first leaf, at levels 1 to 19 the empty roots on the right. The carry loop is evaluated at `n = 1` (`carry_one_body3`, `carry_done_body3`).
* `append_index56` (AspisTreeAppendIndex56.lean:15), `old_index_one56` (:88), `membership_of_append56` (:113): `next.next_leaf_index = n + 1` for every successful append at a non-full tree with canonical inputs, and the old index `1` as a conclusion of `validate_with_empty_roots T empty = ok (Ok ())` and `next.next_leaf_index = 2`.
  The deposit witness (`LoadFacts54`) exports the validity, the append and the new index but not the old index; this recovers it without an added premise.
* The note link in `history56`: the withdrawal's request reads `inputsW.lane.tree.root` as anchor root (`inputsW.request = ⟨.., .Withdrawal (WithdrawalValue56 inputsW.lane.tree.root nul chg ..)⟩`), the checkpoint's root is that root, and the deposit's leaf digest
  (the one the deposit appended: `append_one_to_validated_with_empty_roots inputsD.lane.tree leafDigest empty = ok (Ok (inputsW.lane.tree, inputsD.append))`) has its authentication path to it.
* What the link does not establish: that the nullifier `nul` is derived from the deposited note (that relation is the opaque verifier's, not modelled); that a checkpoint with global root `next.root` exists in a real run (the checkpoint update is another instruction and is not in this history: the deposit does not
  write the checkpoint account, and the withdrawal's entry world is a parameter); anything about the page's retained roots (the Pool does not compare the anchor with them).

## (3) `history56` (AspisHistoryTop56.lean:44), with `world_agreement56` (AspisWorldAgreement56.lean:17)

Before/after against `history55`: see the comment above the theorem and PREMISES.md. In short: `z` as head existential is replaced by `nul`; new universal parameters `p0 chg rtr o ownerKey` with canonicality and constructor facts; `cross` is `.. → Shared54 i j ∨ (i = 4 ∧ j = 13)`; new
`ownerLink : (raw_d 4).key = (raw_w 13).key → ownerKey = (raw_d 5).key`; the conclusion adds the request and checkpoint equations and the membership path. Unchanged: every other premise, the conclusion's world agreement in owner and data, `Transactions13` for the four transactions, `SolvencyConclusion4`,
vault amounts `0, 1, 1, 1, 0`, the deposit and debit sums `1`, `1`.
The coincidence branch: the world agreement takes the shared-pair relation `Shared56 e` (the six pairs, and `(4, 13)` when `e : (raw_d 4).key = (raw_w 13).key`); the seventh record is `SourceCopy10` against the withdrawal's entry image of its account 13, equal in owner and in data when the mint bytes agree (`k3`) and `o` is the
depositor's wallet bytes (`ownerBytes`, from `ownerLink`, `ownerCtor` and the byte round-trip of the pinned key rows).

Which premises of the withdrawal witness this discharges (as inputs of `tx_class56_withdrawalV1`): the tree premises `emptyOk`, `indexTwo`, `treeRoot`, `treeNodes`, `treeShape`, `prevCanonical` (from the deposit's facts, as in round 55); `hg` (by `rfl`: the anchor and the checkpoint root are both `next.root`) and `anrC`
(`next.root` canonical, from the deposit); the lane equation for `nul` (`lane_digest53`). Not discharged: the digests `chg`, `rtr`, `p0`, `o` are universally quantified parameters, the adopted rows and observation hypotheses are premises as before, `hdelay`, `verifierPool`, `verifierToken`, the key facts. The source-to-destination coincidence
is now inside the theorem; the other coincidences between a deposit and a withdrawal account (any pair other than the six and `(4, 13)`) are still excluded by `cross`: the wallet or another deposit account among the withdrawal's accounts, or the vault, page, lane or master at another position, have no model.

## Item (4): not reached

General amounts `A, d, w`: every image of the two witnesses uses the literal amounts `0` and `1`; the `U8` amount byte and the one-unit TransferChecked builder (`planIx`, `transferOne2`) are literals in the modules below the tower. Nothing was started.

## What this does not establish

* Not a satisfier of the whole premise package: the adopted rows and the per-execution domain facts are hypotheses; the infos are not constructed.
* The withdrawn note is not shown to be the deposited note: the nullifier relation is the verifier's.
* The vault's initial record is a premise (`Initial11`); one lane, index 1 to 2, the V1 registry branch, amounts 0 and 1 only.
* The coincidence branches other than the source/destination account are excluded by `cross`; `ownerLink` is a JOIN premise about the one shared token account, vacuous when the accounts differ.
* The primitive observation hypotheses and the adopted rows are premises as in rounds 23, 53, 54, 55; no physical instantiation; the verifier's soundness and release artifacts are untouched.

## Hypotheses of this round, with classes

PREMISES.md (full table). Raised limits: `set_option maxHeartbeats 800000 in` on `relative_coherent56` and on `history56`, each declaration-scoped with its reason in the comment above it. No other module raises a limit.

## Resources and validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). Every compile attempt, final or not, ran in its own capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0, `-j1 -M7000`): 55 attempts, 17 final receipts in COMPILES.json, 38 earlier attempts
(elaboration errors, and compiles of sources later edited: a renamed variable, a comment); none of the 38 is a receipt. No attempt exceeded the cap. `#print axioms` for every new theorem in AXIOMS.md (only `propext`, `Classical.choice`, `Quot.sound` and pinned emitted declarations). No old module was recompiled; no concrete hash,
tree or recurrence was evaluated.

## Handoff

Established: `withdrawal_delta56`, `settle56`, `token_plan56`, `request_accounts56`, `load_relative56`, `relative_prefix56`, `withdrawal_result_validation56`, `continuation_values56`, `complete_observed56`, `relative_coherent56`, `relative_whole_and_consistent56`, `tx_class56_withdrawalV1`,
`rec_loop_climb56`, `reconstruct_two56`, `leaf_membership56`, `append_index56`, `old_index_one56`, `membership_of_append56`, `world_agreement56`, `history56`. Assumptions retained: those of `history55` with `cross` weakened and `ownerLink` added. Remaining: general amounts; the coincidence branches other than
source/destination; the V2 branch and a general lane index; the nullifier-to-note relation; the checkpoint update that makes a checkpoint hold `next.root`; the physical instantiation.
Next deliverable: general amounts `A, d, w`, or the checkpoint update as a transaction in the history (so that the checkpoint root equals `next.root` by a proved instruction rather than by the withdrawal's initial world).

landing check exits 0.

Status: target not yet established.
