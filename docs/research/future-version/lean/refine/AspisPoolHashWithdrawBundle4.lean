import AspisPoolHashWithdrawalRequest4
import AspisPoolHashHint4
import AspisPoolHashCheckpointCodec4
import AspisPoolHashInvariantFrontier4
import AspisPoolHashMarkerEncoding4
import AspisPoolHashMarkerPack4
import AspisPoolHashRegistryCorrected4
import AspisPoolHashWithdrawalValues4
import AspisPoolHashNextLane4
import AspisPoolHashAuthenticatedLane4
import AspisPoolHashResultEncoding4
import AspisPoolHashTerminalCodec4
import AspisPoolHashWireTag4

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix21 AspisRefine.BorrowFix22

/-- The twelve unchanged computation propositions other than the refuted registry target. -/
theorem proved_targets_withdraw4 :
    WithdrawalRequestBoundedGoal18 ∧ HintSplitGoal18 ∧ CheckpointCodecGoal18 ∧ InvariantFrontierGoal19 ∧
    MarkerEncodingGoal18 ∧ MarkerPackGoal18 ∧ WithdrawalResultValidationGoal22 ∧ NextLaneRowGoal18 ∧
    AuthenticatedLanePositiveGoal22 ∧ ResultEncodingGoal18 ∧ TerminalResultCodecGoal18 ∧ WithdrawalWireTagGoal22 :=
  ⟨withdrawal_request4,hint_split4,checkpoint_codec4,invariant_frontier4,marker_encoding4,marker_pack4,
    withdrawal_result_validation4,next_lane4,authenticated_lane4,result_encoding4,terminal_result_codec4,withdrawal_wire_tag4⟩

/-- The unchanged consumer bundle cannot be supplied under its adopted byte-comparison row. -/
theorem closed_targets_withdraw4_impossible
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) : ¬ Closed22c := by
  intro closed
  exact registry_images_false4 row closed.2.2.1

#print axioms proved_targets_withdraw4
#print axioms closed_targets_withdraw4_impossible
end AspisRefine.PoolHash4
