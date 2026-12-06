import AspisWithdrawComputationCorrection18

/-! Remaining plain encoding targets. SDK parsers and registry authentication
are excluded from this inventory and remain environment obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12

def ResultEncodingGoal18 : Prop :=
  ∀ result : TerminalResult18,
    aspis_statement.pool_v1.pair_forest_terminal.validate_result result = .ok (.Ok ()) →
    ∃ bytes : Array U8 792#usize,
      aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok bytes)

def AuthenticatedLaneEncodingGoal18 : Prop :=
  ∀ lane : Lane12,
    NonzeroBytes18 lane.master → lane.lane_id.val < 8 → lane.tree.next_leaf_index.val ≤ 1048576 →
    CanonicalWords11 lane.tree.root → CanonicalNodes12 lane.tree.frontier →
    ∃ bytes : Array U8 768#usize,
      pair_forest.encode_lane_from_authenticated_result_v1 lane = .ok (.Ok bytes)

/-- Reused pinned-source inverse; this does not manufacture encoder success. -/
theorem request_roundtrip_on_image18
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (request : Request18) (bytes : Array U8 320#usize)
    (encoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request =
      .ok (.Ok bytes)) :
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      (Array.to_slice bytes) = .ok (.Ok request) := request_codec_roundtrip row request bytes encoded

#print axioms ResultEncodingGoal18
#print axioms AuthenticatedLaneEncodingGoal18
#print axioms request_roundtrip_on_image18
end AspisRefine.BorrowFix18
end
