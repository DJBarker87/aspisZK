# Round 60 premises

Classes: ADOPTED (owner-adopted row or contract, unchanged), DOMAIN (fact about program identifiers, keys or the account set), SOURCE (success of an emitted function, or a decoded value of it), EMITTED-CHECK (an equation the emitted code itself compares), CODEC-OBLIGATION (a statement about the emitted master codec on a checkpointed master, open until proved), VALIDITY (a fact the emitted encoder or validator establishes on a written value, taken here as a hypothesis; discharge from the encoder's success is open), BOUND (a numeric bound on a parameter), OPEN-DERIVATION (to be derived from an adopted row; derivation open). No hypothesis carries the conclusion it is used for.

## `tx_class60_withdrawalV1` (AspisWithdrawV1Class60.lean) and the new copies of the round 53 to 56 tower
New parameters: `seq` (checkpoint sequence = anchor sequence), `lseq` (the checkpoint's eight lane sequences), `nx` (the master's next checkpoint sequence), `mlast` (the master's last lane sequences).
* `seqB : seq.val <= 1048576` (BOUND). Used by the marker check and the request check. `marker_rejects_large_seq60` compiles that the emitted marker validation rejects `seq` above 1048576, so the bound is necessary for a withdrawal against that checkpoint.
* `lseqB`, `mlastB : every lane sequence <= 1048576` (BOUND; EMITTED-CHECK: `any_lane_sequence_above_capacity` in the checkpoint and master validation).
* `nxNZ : nx <> 0` (EMITTED-CHECK: `validate_master`, `has_checkpoint` implies a nonzero next sequence).
* `masterCodec : MasterCodecGoal60` (CODEC-OBLIGATION). `master_codec3` proves the analogous statement only for `has_checkpoint = false` and zero sequences. Not proved for a checkpointed master. This is a missing source-refinement proof, not a cryptographic assumption.
* All premises of round 56 are kept with their classes: the closed targets `closedLoad`, `closedMarker` etc. (proved, `closed_groups25`), `fixed : Fixed10` (ADOPTED rows), `candidateC`, `thenRow`, `systemTokenRow` (ADOPTED), the key and account-set facts (DOMAIN), the observation hypotheses `Obs60`, `ObsLoad19`-form (SOURCE observations), `PoolBorrowCarried`, `poolAccountInfoClone` (ADOPTED forms).
* `hg : ckr = anr` is kept: the emitted request/account validation compares the checkpoint's `global_root` with the request's `anchor_root` (EMITTED-CHECK).

Which emitted check constrains which field (all compiled in the tower of this round):
* Request `anchor_sequence` (= `seq`): compared with the checkpoint's `checkpoint_sequence` in `validate_pair_forest_request_accounts_v1`, and with `common.checkpoint_sequence` in `validate_pool_v1_pair_forest_terminal_statement_v1`; encoded within the request bound `seq <= 1048576`; retained in the marker, whose validation bounds it by 1048576.
* Checkpoint `checkpoint_sequence`: enters the checkpoint account's address (`CheckpointSeeds19`, program-derived address with the stored bump) and the two comparisons above. Nothing compares it with the master's `next_checkpoint_sequence`.
* Checkpoint `lane_sequences` (`lseq`): only the capacity bound in the checkpoint decode and encode. Nothing compares them with the lane's `next_leaf_index`.
* Checkpoint `global_root`: canonical (decode), equal to the request's `anchor_root` and to `common.historical_global_anchor`, retained in the marker.
* Master `has_checkpoint`, `next_checkpoint_sequence` (`nx`), `last_checkpoint_lane_sequences` (`mlast`): only `validate_master` (a master with `has_checkpoint` has nonzero next sequence; without it the next sequence and last sequences are zero; the last sequences are within capacity). The withdrawal reads no other use of them.
* Master identity (pool, deployment, asset), policy and mask: compared with the request (pool, deployment, asset id), with the checkpoint (pool, deployment) and with the lane (pool, lane bit), as in round 56.

## `joint_load60`, `master_eq60`, `nx_nonzero60` (AspisCheckpointWithdrawJoint60.lean)
* `h`, the successful run of `process_pair_forest_checkpoint_with_runtime_v1` (SOURCE); `hraw0`, `hraw1` (DOMAIN: the withdrawal's accounts 0 and 1 are the accounts the run was given at the master and checkpoint indices).
* `eachRef`, `mapRow` (ADOPTED, owner item 33), `fixed`, `masterCodec` as above.
* Facts about the decoded master and the written value, taken as hypotheses of the second half of the statement: `to_bytes (raw 0).key = pool bytes` (SOURCE observation); `mv.identity.asset_mint`, `token_program`, `asset_id = 1`, `verifier_policy = (0, registry, authority, binding)`, `initialized_lane_mask = 255` (DOMAIN: the shape of master the withdrawal tower covers); `mv.next_checkpoint_sequence <= 1048576`, every `laneSeq <= 1048576` (BOUND); `CanonicalWords11 G` and the nonzero list (VALIDITY: the emitted encoder of the stored values checks them; not yet derived from the encoder's success).
* Not assumed and not derived here: that the lane decode of the checkpoint returns the lane image a deposit wrote; that a source-shaped run exists; the lane and request of the withdrawal.

## Inherited, classified for the owner (not used by the new theorems)
* `AtSuccessfulSites26` (deposit Layer 1 antecedent) and `AtSitesCk59` (checkpoint class): OPEN-DERIVATION, to be derived from adopted row R (owner item 32, "A program makes no calls except the ones its own code asks the runtime to make"); derivation open. Neither appears in a statement of this round.
* The array each_ref and map rows used by the checkpoint reading: ADOPTED (owner item 33), previously drafted as `arrayEachRef59`, `arrayMapPool59`.
