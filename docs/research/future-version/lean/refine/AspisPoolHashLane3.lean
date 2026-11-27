import AspisPoolHashChainCertified3
import AspisPoolHashLaneRejection3

/-! The original row-relative lane target admits the same incoherent table. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open AspisRefine.BorrowFix12 AspisRefine.PoolHash3.Cert

theorem unrestricted_lane_encoding_false3
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) : ¬LaneEncodingGoal12 :=
  lane_encoding_false_of_cells3 row chain3 bad_root3 (fun i hi => chain_canonical3 i (by omega))
    (fun i hi => checked_chain_nat3 i (by omega)) checked_mixed_cell3 checked_root_different3

#print axioms unrestricted_lane_encoding_false3
end AspisRefine.PoolHash3
end
