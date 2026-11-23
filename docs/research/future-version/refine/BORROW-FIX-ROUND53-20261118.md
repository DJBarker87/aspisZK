# Round 53 -- the withdrawal witness at an arbitrary lane; the two kind-class witnesses in the current class; the deposit witness with open images and the history are not reached

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND53-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND53-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND53-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND53-20261118-evidence/AXIOMS.md).

## Result

(1) done, for lane index L < 8 and for the lane tree of next leaf index 2 of round 52. The round 52 withdrawal witness read the lane of
`pool_v1_pair_forest_output_lane_v1 ZeroDigest11`, which is lane 0. Here the digest of the withdrawal's public values is a canonical parameter
`z : Digest12` in every role in which round 52 used `ZeroDigest11` (anchor root, nullifier, change commitment, checkpoint global root, first retained
root, result roots), and the lane the withdrawal reads is the lane of `z`. `lane_digest53` gives, for every `L < 8`, a canonical `z` with output lane `L`;
`lane_routing53` applies it to the lane the deposit actually lands in, whatever the commitment is. No hash value is chosen or evaluated.
(2) partly: the ExistingSamePage deposit and the withdrawal (V1 registry branch, lane tree of index 2) are placed in the class `kind` of `TxClass51`
(`tx_class53_existing`, `tx_class53_withdrawalV1_51`); the deposit witness with its lane, page and root images as parameters is not reached. (3) not reached.
Exact stopping point below.

16 new modules, each compiled once in its final form in a capped slot (receipts in COMPILES.json; the three modules edited after their first compile,
`CoherentWitness53`, `JointWitness53`, `V1Class53`, were compiled again in their final form and only the final compiles are receipts). `origin/future-version`
fetched and merged first. No old file is edited. Largest wall time 1 min 1 s (`AspisWithdrawCoherentWitness53`), largest peak RSS 6.4 GB, swap 0.

## (1) The tower with a digest parameter, module by module

All declarations are in `AspisRefine.BorrowFix53`. The module list is the round 52 withdrawal tower with `ZeroDigest11` replaced by `z`; every proof is the
round 19 to 52 proof with `zc : CanonicalWords11 z` for `zero_canonical11`, the one new proof being `nm_canonical53`.

* `AspisWithdrawBase53.lean`: `WithdrawalValue53 z`, `CheckpointValue53 z`, `MarkerPlain53 z`, `checkpoint_request_bindings53` (line 30), `nm_canonical53` (line 48: the
  emitted `nullifier_marker.digest_is_canonical z` returns true for a canonical `z`; eight indexed reads), `marker_valid53` (line 85), `ObsMarker53`, `ObsPrepare53`,
  `ObsPrefixConsistent53`, `prefix_consistent53` (line 161: the round 21 definition and theorem; the single occurrence of `ZeroDigest11` is the marker hash input).
* `AspisWithdrawPage53.lean`: `Page53 z laneBytes prev lane` (roots `z`, `prev`, the lane's root; `filled = 3`), `page_boundary53` (line 25).
* `AspisWithdrawLoad53.lean`: `request_accounts53` (line 22), `load_relative53` (line 69).
* `AspisWithdrawRelativePrefix53.lean`: `relative_prefix53` (line 22).
* `AspisWithdrawGeneral53.lean`: `ResultValue53`, `Common53`, `withdrawal_result_validation53` (line 30). `AspisWithdrawValues53.lean`: `continuation_values53` (line 23).
* `AspisWithdrawObservations53.lean`: `Obs53`. `AspisWithdrawObsConsistent53.lean`: `ObsConsistent53`, `obs_consistent53` (line 40).
* `AspisWithdrawComplete53.lean`: `complete_observed53` (line 22). `AspisWithdrawCoherentWitness53.lean`: `relative_coherent53` (line 30).
* `AspisWithdrawJointWitness53.lean`: `relative_whole_and_consistent53` (line 24). `AspisWithdrawV1Class53.lean`: `tx_class53_withdrawalV1` (line 29, class `TxClass45`).
* `AspisLaneDigest53.lean`: `LaneDigest53 k` (first word `k`, the other seven 0), `lane_digest_byte0_53 .. lane_digest_byte7_53` (the first canonical byte of the eight digests; eight
  `decide +kernel` over the 32-byte encoding, as `first_byte_zero52`), `lane_cases53`, `lane_digest53` (line 121), `lane_routing53` (line 139).

* `AspisWithdrawClass53.lean`: `withdraw_weak53` (the full antecedent gives `WithdrawAntecedent18w`), `withdraw_shape53` (`withdraw_shape46` with row F and `tag12Packs47`),
  `withdraw_class53` (`withdraw_class52` concluding `TxClass51`; extra premise `planIx`, the plan's Token instruction is the one-unit TransferChecked builder `transferOne2`, true of `Plan21` by `rfl`).
  `AspisWithdrawV1Class51_53.lean`: `tx_class53_withdrawalV1_51` (`tx_class53_withdrawalV1` concluding `TxClass51`).
* `AspisDepositClass53.lean`: `deposit_shape53` (`deposit_shape45` with row F and `tag12Packs47`), `tx_class53_existing` (`tx_class45_existing` concluding `TxClass51`; the weak antecedent is
  `weak_of_full16 ant`, the not-frozen facts for the Token call's source and vault come from the entry images `c4`, `c6` through `entry_notFrozen51`, the decoding of the chosen Token instruction from `chosen_wire10`).

Modules reused unchanged from round 52 because they mention none of the replaced values: `PageThree52`, `LaneCounter52`, `Writes52`, `TailConsistency52`, `Verify52`,
`Antecedent52`, `Kind52` (`withdraw_class52`), and `Completed52`, `CompletedFull52`.

What the top theorems state. `relative_whole_and_consistent53 z zc ..` and `tx_class53_withdrawalV1 z zc ..` are `relative_whole_and_consistent52` and
`tx_class52_withdrawalV1` with `WithdrawalValue19`, `CheckpointValue19`, `MarkerPlain21`, `Page52`, `Obs52`, `ObsConsistent52` replaced by their `z` forms, with the lane tree and the previous root
still parameters (index 2), and with one added conjunct of the conclusion,
`pool_v1_pair_forest_output_lane_v1 z = .ok (.Ok inputs.lane.lane_id)`: the lane account the withdrawal reads is the lane of `z`. The definitions `WithdrawalValue53`, `CheckpointValue53`, `MarkerPlain53`, `Page53` agree with the round 19 to 52 ones at `z = ZeroDigest11` (stated here, not proved as a theorem). `lane_routing53`: for every canonical commitment there are a lane `L < 8` and a canonical `z` with
`pool_v1_pair_forest_deposit_lane_v1 commitment = ok (Ok L)` and `pool_v1_pair_forest_output_lane_v1 z = ok (Ok L)`.
Scope: a relative witness for the emitted Pool code (images, observation tables, Layer 1 antecedent), conditional on the carried-cell and clone rows and the observation set; not a security
theorem; it identifies no deposit state with its pre-images. It does not say the note withdrawn is the note deposited: the withdrawal's public values are all `z`.

Not changed: index 2 only (a general index needs the page decode at `filled = k + 1`); the V2 registry branch; the round 25 tower for the lane of index 1 is untouched.

## (2) Where the work stops

Done: blocker 2 (lane routing), by (1); blocker 3 (the class witnesses for the two kinds): the withdrawal and the ExistingSamePage deposit are in `TxClass51` with a constructed `exec` that
satisfies row F (`frozenRefuses49`) at its admitted calls and `tag12Packs47`. No premise is added: the extra premise `planIx` of `withdraw_class53` holds of the round 25 plan by `rfl`.

Not started: the deposit witness with its lane, page and root images as parameters and its post-state images computed from its pre-state (blocker 1), and the world agreement at the 17 keys
(blocker 4). What blocker 1 needs, from reading the round 23 and 46 files: `relative_whole_and_consistent23` closes `laneImage`, `pageImage`, `rootBytes`, `inputs` existentially (they come from
`load_relative14` and `select_relative14` through `whole_relative14`, AspisDepositExecution14.lean:55); its conclusion says nothing about them beyond `inputs.master`. The strengthening is
`deposit_next_counter46`'s proof (AspisSharedLaneConflict46.lean:63), which already derives the prepared image from `lane_encode3` and `append_coherent3`, stated as the equation
`inputs.next_lane_image = laneBytes3 master laneId bump next` for the appended tree `next` of index 2 (the tree premises of the round 52 and 53 withdrawal theorems), together with the page
image `PageImage13 laneBytes (digestEncoderBytes ZeroDigest11) (digestEncoderBytes tree0.root)` and `rootBytes = digestEncoderBytes next.root`. The page bytes after the deposit's two splices
(128 to 160 and 56 to 58) would then be matched with `PageImage52 .. (digestEncoderBytes z) (digestEncoderBytes tree0.root) (digestEncoderBytes next.root)`; for this the first retained root of the
deposit's page (`ZeroDigest11` in round 23) has to be `z` of the withdrawal, so the deposit witness must take that root as a parameter too (with `z = ZeroDigest11` the lane is 0).
No conflict between the images was found or compiled; none was looked for beyond reading the image definitions. No vault amount and no deposit or debit sum is evaluated.

## Hypotheses of this round, with classes

PREMISES.md (full table). New: `z`, `zc` (DOMAIN). Retained unchanged: every premise of the round 52 theorems. Raised limit: one `set_option maxHeartbeats 800000 in` on `relative_coherent53`, the
round 52 value, reason in the comment above it.

## Not covered

The deposit, failed transaction, withdrawal tuple and everything downstream of it; the vault amounts and deposit and debit sums; the V2 registry branch; general index;
the physical instantiation of `exec`, `Raw6`, `execLink46`; the frozen-vault and other adopted rows as in round 51; the proof verifier's soundness; release artifacts.

## Validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). 16 new Lean modules, each compiled once in its final form on the build host in a capped slot
(MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0, `-j1 -M7000`); receipts in COMPILES.json; `#print axioms` for every new theorem in AXIOMS.md (only `propext`, `Classical.choice`, `Quot.sound`
and pinned emitted declarations). No old module was recompiled. Compiled kernel evaluations: eight `decide +kernel` over 32-byte digest encodings in `AspisLaneDigest53`.

## Handoff

Established: `nm_canonical53`, `marker_valid53`, `prefix_consistent53`, `page_boundary53`, `request_accounts53`, `load_relative53`, `relative_prefix53`, `withdrawal_result_validation53`,
`continuation_values53`, `obs_consistent53`, `complete_observed53`, `relative_coherent53`, `relative_whole_and_consistent53`, `tx_class53_withdrawalV1`, `lane_digest53`, `lane_routing53`, `withdraw_weak53`, `withdraw_shape53`, `withdraw_class53`, `tx_class53_withdrawalV1_51`, `deposit_shape53`, `tx_class53_existing`.
Remaining blockers: 1 and 4 above. Next deliverable: a deposit witness whose conclusion exposes `laneImage`, `inputs.next_lane_image`, `pageImage`, `rootBytes` and the post-append tree with the
first retained root a parameter, then the world agreement at the 17 keys (failed transaction between), then the threading through `Transactions13` into `sequence_solvency51`.

landing check exits 0.

Status: target not yet established.
