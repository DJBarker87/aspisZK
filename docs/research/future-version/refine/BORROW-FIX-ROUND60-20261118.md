# Round 60 -- the withdrawal tower over the master and checkpoint values of a real checkpoint run; the joint read/write check at the load stage; history60 not built

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND60-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND60-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND60-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND60-20261118-evidence/AXIOMS.md).

## Result

(1) Done. The round 53 to 56 withdrawal tower is restated in new files with the master value, the checkpoint sequence, the checkpoint's lane sequences and the request's anchor sequence as parameters (`tx_class60_withdrawalV1`).
(2) Done at the load stage, with the premises listed in PREMISES.md (`joint_load60`): the withdrawal reads exactly the images a successful checkpoint run wrote and its load stage passes on them, anchor root = `G`.
(3) `history60` not built. (4) Not reached.

Where this round stopped: after item (2). `origin/future-version` merged first. No old file is edited. Seventeen new modules, each with one final clean compile in the X21 environment (pin 25693841f3e), listed in COMPILES.json.

## Item (1): the tower with parameters

New files `AspisWithdraw{Owner,Base,General,Values,Observations,Load,Complete,RelativePrefix,CoherentWitness,JointWitness,V1Class}60.lean` are the round 56 files with their identifiers renamed and the following changes; the proofs are the round 56 proofs, reused by copy and congruence, with the constants replaced by parameters.

* `WithdrawalValue60 seq ..` (AspisWithdrawOwner60.lean:30): anchor sequence `seq` (was 1). `CheckpointValue60 seq lseq ..` (:35): sequence `seq`, lane sequences `lseq` (were 1 and eight times 1). `MarkerPlain60 seq ..` (:39): retained anchor sequence `seq`. `MasterValue60 .. nx mlast` (:45): `has_checkpoint = true`, next sequence `nx`, last lane sequences `mlast` (was `MasterValue12`: false, 0, zeros); identity, mutable-authority policy and full lane mask as before.
* `MasterCodecGoal60` (:56): the codec target for a checkpointed master (encoder succeeds, decoder returns the value), in the form of `MasterCodecGoal12`. `master_codec3` proves only the `has_checkpoint = false`, zero-sequence case, so the target is a premise of the tower (`masterCodec`), classed CODEC-OBLIGATION. Everything else that `load_relative56` took from the closed targets is unchanged.
* New premises of every digest-level theorem: `seqB`, `lseqB`, `nxNZ`, `mlastB`, `masterCodec` (PREMISES.md). The bounds are the emitted checks' own: the marker validation bounds the retained sequence by the leaf capacity (the bound is needed: `marker_rejects_large_seq60`, AspisWithdrawSeqCap60.lean:16, compiles that a larger sequence is rejected); the checkpoint and master validation bound every lane sequence; `validate_master` makes the next sequence nonzero once `has_checkpoint` holds.
* `request_accounts60` (AspisWithdrawLoad60.lean:25) and `load_relative60` (:73): the request/account validation and the load stage for the parameterised values. `tx_class60_withdrawalV1` (AspisWithdrawV1Class60.lean:29): the class statement of round 56 at these values (kind class of `TxClass51`, `CompletedFull60`, the checkpoint address clause).
* Memory restructure. The first compile of `tx_class60_withdrawalV1` ended at the interpreter memory limit of the standard command line (-M7000; 10 attempts of the module and of statement-only probes, exit 134, peak about 7.18 GB; the round 56 module had peaked at 6.9 GB). The statement was split into two definitions, `ClassTail60` (AspisWithdrawClassTail60.lean:25, the part after the existential bundle, text unchanged) and `TxTail60` (AspisWithdrawTxTail60.lean:26, the transaction-class conjunct). The theorem proves `ClassTail60 ..` by `unfold`. Final compile 6.24 GB peak. No limit was raised for this.
* Declaration-scoped limit: `relative_coherent60` keeps `set_option maxHeartbeats 800000 in` (round 56 had the same); with the default 200000 it ends in a `whnf` timeout (compiled, attempt not a receipt). The reason is in a comment at the declaration.

What the tower does not do: the withdrawal's lane tree is still the one of index 2 with the deposit's shape; the relation between the lane's index and `lseq` is not compared by the emitted withdrawal and is not stated.

## Item (2): the joint check (scope)

`joint_load60` (AspisCheckpointWithdrawJoint60.lean:48), with `plan_value60` (AspisCheckpointPlanValue60.lean:21: the whole next master `{ mv with has_checkpoint := true, next_checkpoint_sequence := nx, last_checkpoint_lane_sequences := laneSeq }`, `nx` the checked successor), `checkpoint_stored60`, `checkpoint_run_stored60` (AspisCheckpointRunStored60.lean:46, the round 59 proofs with the whole next master) and `master_eq60`, `nx_nonzero60`.

Statement. From a successful run of `process_pair_forest_checkpoint_with_runtime_v1` and a withdrawal account table whose accounts 0 and 1 are the accounts the run was given at the master and checkpoint indices: the checkpoint writer's data (planned images, decoded master `mv`, lane states `ls`, global root `G`, address, bump, `laneSeq`, `nx`) exist; and under the listed hypotheses (PREMISES.md) the tower's `load_relative60`, instantiated at `seq := mv.next_checkpoint_sequence`, `lseq := mlast := laneSeq`, `nx`, `anr = ckr = G`, gives inputs with: master `= { mv with ..}` and master image `= planned.next_master_image`; checkpoint `= Stored59 G pool deployment bump seq laneSeq` and checkpoint image `= planned.checkpoint_image`; anchor root `G`; the PDA observation `create_program_address (CheckpointSeeds19 ..) pool = ok (Ok (raw 1).key)` (from `same_account59`); and `load_terminal_inputs_v1` succeeds under `ObsLoad19`.

Scope, stated exactly (owner item 31: the withdrawal lift stays suspended until a joint witness over images written by a real checkpoint run compiles). This is that witness for the load stage only: the master, checkpoint and request equalities, the codec of the images, the checkpoint address, and the request/account validation. It is not the whole withdrawal: the stages after the load (verifier call, marker, settlement) are covered by `tx_class60_withdrawalV1` at the same parameters, but the two theorems are not yet composed into one statement over one account table. It does not show that a source-shaped run exists, that the lane decode of the checkpoint returns the lane a deposit wrote, or that the observation hypotheses hold. The hypotheses of the second half (bounds, canonical `G`, nonzero list, master shape, `masterCodec`) are listed in PREMISES.md with their classes; the VALIDITY ones (canonical `G`, nonzero identity bytes) are facts the emitted encoder establishes and have not been derived from its success.

Finding. The checkpoint instruction does not bound `next_checkpoint_sequence` by the leaf capacity, but the withdrawal's marker validation does (`marker_rejects_large_seq60`). A checkpoint stored at a sequence above 1048576 cannot be withdrawn against. This is a restriction on the withdrawal side for very long checkpoint histories, not a counterexample to a safety property; `joint_load60` carries the bound as `seqB`.

## Item (3): history60

Not built. Blockers in order: (a) the lane decode of `decode_checkpoint_lanes_box_v1` returning the lane images the deposit wrote (`decode_lane_account_from_program_invariant_v1`, `Vec.push`, `into_boxed_slice`, `try_from`, none evaluated), needed for `r lane = next.root` and for `laneSeq`; (b) a source-shaped run of the checkpoint instruction and its observations; (c) composing `joint_load60` and `tx_class60_withdrawalV1` over one account table, and re-running the deposit, failed-transaction and lamport-credit parts of `history56` on the new tower (the 436-line `history56` composition, which already needs a raised heartbeat limit); (d) the master codec for a checkpointed master. `AtSuccessfulSites26` and `AtSitesCk59` are classed in PREMISES.md as to be derived from adopted row R (item 32); the derivation is open.

## Item (4)

Not reached.

## Hypotheses

PREMISES.md, with the class of each. No new axiom, no `sorry`, no `native_decide`. Rows used: the ones of round 56, and `arrayEachRef59`, `arrayMapPool59` (adopted as owner item 33).

## Resources and validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). Every compile attempt ran in its own capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0, `-j1 -M7000`): 47 attempts. 17 final receipts in COMPILES.json; the other 30 are not receipts: 8 are elaboration errors in sources later edited, 10 stopped at the interpreter memory limit (the first compile of `tx_class60_withdrawalV1` and statement-only probes that located the cost, restructured as described, never rerun larger), 12 are earlier clean compiles of sources since edited or of probe files, and the comment-only edits of two modules were recompiled so every receipt matches the committed source. Largest wall time 53.2 s (`relative_coherent60`), largest peak RSS 6.67 GB, largest cgroup peak 2.2 GB, swap 0. `#print axioms` for every new theorem is in AXIOMS.md and in COMPILES.json: only `propext`, `Classical.choice`, `Quot.sound` and constants declared in the pinned emission's external files; no `sorryAx`, no `ofReduceBool`. No old module was recompiled. No concrete hash, tree or recurrence was evaluated. No background job was left running.

## Handoff

Established: the parameterised tower (`tx_class60_withdrawalV1` and its files), the sequence-cap rejection (`marker_rejects_large_seq60`), the whole next master of the checkpoint plan (`plan_value60`, `checkpoint_run_stored60`), the load-stage joint check (`joint_load60`).
Assumptions: PREMISES.md. Added: `seqB`, `lseqB`, `nxNZ`, `mlastB`, `masterCodec`; the VALIDITY hypotheses of `joint_load60`. Retained: the round 56 tower's.
Remaining: the checkpointed-master codec, deriving the VALIDITY facts from the encoder's success, the lane decode, a source-shaped checkpoint run, the composed history, general amounts, and the derivation of `AtSuccessfulSites26`, `AtSitesCk59` from row R.
Next deliverable: the master codec for a checkpointed master (remove `masterCodec`), then the lane decode, then `history60`.

landing check exits 0.

Status: target not yet established.
