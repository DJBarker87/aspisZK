import AspisPoolHashLateEncode4
import AspisWithdrawCoherentValues22
import AspisPoolHashResultEquality4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP AspisRefine.Pool AspisRefine.Payment.Codecs
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix22
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_terminal

theorem output_lane_bound4 (digest : Digest12) (canonical : CanonicalWords11 digest) (output : U8)
    (routed : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 digest = .ok (.Ok output)) :
    output.val < 8 := by
  have same : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 digest =
      aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 digest := by
    unfold aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1
      aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1
    rfl
  obtain ⟨lane,he,bound⟩ := deposit_lane_success digest canonical
  rw [←same,routed] at he
  cases core.result.Result.Ok.inj (Result.ok_injective he)
  exact bound

theorem withdrawal_result_validation4 : WithdrawalResultValidationGoal22 := by
  intro row master checkpoint lane deployment destination delivery fee payout old output empty nonzero feeShape oldIndex root nodes routed emptyOk emptyCanonical
  have masterNz := nonzero master (by simp)
  have checkpointNz := nonzero checkpoint (by simp)
  have laneNz := nonzero lane (by simp)
  have deploymentNz := nonzero deployment (by simp)
  have destinationNz := nonzero destination (by simp)
  dsimp only [NonzeroBytes18] at masterNz checkpointNz laneNz
  let result := ResultValue22 master lane output empty
  let common := Common22 master checkpoint lane deployment old output result
  let payment := WithdrawalValue19 master deployment destination delivery fee payout
  have outBound := output_lane_bound4 ZeroDigest11 zero_canonical11 output routed
  have frontier := empty_frontier22 empty emptyCanonical 2#u64
  have afterValid : aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate result.verified_afterstate = .ok (.Ok ()) :=
    afterstate_valid4 _ (by change 0 < (2#u64).val; decide) (by change (2#u64).val ≤ 1048576; decide)
      zero_canonical11 frontier.1
  obtain ⟨afterImage,afterEncoded⟩ := afterstate_encode_success4 _ afterValid
  dsimp only [result,ResultValue22] at afterEncoded
  have resultValid : validate_result result = .ok (.Ok ()) := by
    unfold validate_result
    simp only [result,ResultValue22,nonzero_compare3 _ masterNz,nonzero_compare3 _ laneNz,
      routed,bind_ok,Bool.false_eq_true,ite_false,bne_self_eq_false,afterEncoded,
      core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
  have liveValid : aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1 common.lane_transition.live_snapshot = .ok (.Ok ()) := by
    apply snapshot_valid4 common.lane_transition.live_snapshot masterNz deploymentNz rfl _ root nodes
    change old.tree.next_leaf_index.val < 1048576
    rw [oldIndex]
    decide
  have before : common.lane_transition.live_snapshot.next_pair_index = 1#u64 := oldIndex
  have after : common.lane_transition.candidate_afterstate.next_pair_index = 2#u64 := rfl
  have wireLength : (Array.to_slice (Array.repeat 1520#usize 0#u8)).val.length = 1520 := by
    change Slice.length (Array.to_slice (Array.repeat 1520#usize 0#u8)) = 1520
    rw [Array.length_to_slice]
    rfl
  obtain ⟨late,lateOk,lateSuccess,lateLength⟩ := spec_result (late_encode_one4 row common.lane_transition
    (Array.to_slice (Array.repeat 1520#usize 0#u8)) wireLength before after liveValid afterValid)
  obtain ⟨lateResult,lateBytes⟩ := late
  dsimp only at lateSuccess
  subst lateResult
  have publicValid : aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 payment = .ok (.Ok ()) := by
    apply withdrawal_public_valid4 payment
    · exact ⟨masterNz,deploymentNz,destinationNz,
        by change (1#u32).val < 2147483647; decide,
        zero_canonical11,zero_canonical11,zero_canonical11,
        by change 0 < (1#u32).val; decide,
        by change (1#u32).val < 1073741824; decide,
        feeShape⟩
    · change (1#u64).val ≤ 1048576
      decide
  have publicEncoded := withdrawal_encode_wire payment publicValid
  dsimp only [payment,WithdrawalValue19] at publicEncoded
  dsimp only [common,Common22,result,ResultValue22] at lateOk
  have statementValid : validate_pool_v1_pair_forest_terminal_statement_v1 (.Withdrawal common payment) = .ok (.Ok ()) := by
    unfold validate_pool_v1_pair_forest_terminal_statement_v1
    simp only [PoolV1PairForestTerminalStatementV1.common,bind_ok,common,Common22,
      nonzero_compare3 _ masterNz,nonzero_compare3 _ checkpointNz,nonzero_compare3 _ laneNz,
      Bool.false_eq_true,ite_false,lift,aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
      lane_id_guard3 _ outBound,publicEncoded,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      statement_public_common,payment,WithdrawalValue19,Aeneas.Std.uncurry,
      core.array.equality.PartialEqArray.ne,byte_array_eq3,decide_true,bne_self_eq_false,
      field_array_ne_self3,routed,Array.to_slice_mut,lateOk]
    simp [-List.reduceReplicate,masterNz,checkpointNz,laneNz,Array.repeat_val,result,ResultValue22,
      bind_tc_eq,field_array_eq3,lateOk,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
  refine ⟨resultValid,?_⟩
  unfold validate_pool_v1_pair_forest_terminal_result_against_statement_v1
  rw [statementValid]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rw [resultValid]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    PoolV1PairForestTerminalStatementV1.common,PoolV1PairForestTerminalStatementV1.transition_kind,
    PoolV1PairForestTerminalStatementV1.nullifier,common,Common22,payment,WithdrawalValue19,result,ResultValue22,
    core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Insts.CoreCmpPartialEqPoolV1TransitionKind.eq,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
    core.array.equality.PartialEqArray.ne,byte_array_eq3,decide_true,bne_self_eq_false,
    field_array_ne_self3,afterstate_eq_self4,Bool.false_eq_true,ite_false,lift]
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    core.array.equality.PartialEqArray.ne,field_array_eq3,afterstate_eq_self4,bind_tc_eq]

#print axioms output_lane_bound4
#print axioms withdrawal_result_validation4
end AspisRefine.PoolHash4
end
