import AspisCheckpointTableViews74

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix75
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix74

/-- The lane view supplies the eight table accounts in their source order. -/
theorem checkpoint_lane_views75 (a : Fin 12 → solana_account_info.AccountInfo) :
    Slice.index_usize (checkpointLanes74 a) 0#usize = .ok (a 1) ∧
    Slice.index_usize (checkpointLanes74 a) 1#usize = .ok (a 2) ∧
    Slice.index_usize (checkpointLanes74 a) 2#usize = .ok (a 3) ∧
    Slice.index_usize (checkpointLanes74 a) 3#usize = .ok (a 4) ∧
    Slice.index_usize (checkpointLanes74 a) 4#usize = .ok (a 5) ∧
    Slice.index_usize (checkpointLanes74 a) 5#usize = .ok (a 6) ∧
    Slice.index_usize (checkpointLanes74 a) 6#usize = .ok (a 7) ∧
    Slice.index_usize (checkpointLanes74 a) 7#usize = .ok (a 8) := by
  simp [checkpointLanes74, Slice.index_usize]

#print axioms checkpoint_lane_views75
end AspisRefine.BorrowFix75
end
