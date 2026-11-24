import AspisCheckpointTable74

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix74
open Aeneas Aeneas.Std AspisX2

def checkpointLanes74 (a : Fin 12 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8] (by scalar_tac)

theorem checkpoint_table_views74 (a : Fin 12 → solana_account_info.AccountInfo) :
    Slice.index_usize (checkpointTable74 a) pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok (a 0) ∧
    Slice.index_usize (checkpointTable74 a) pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok (a 9) ∧
    Slice.index_usize (checkpointTable74 a) pair_forest.FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX = .ok (a 10) ∧
    Slice.index_usize (checkpointTable74 a) pair_forest.FOREST_CHECKPOINT_SYSTEM_ACCOUNT_INDEX = .ok (a 11) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (checkpointTable74 a) {start := 1#usize, «end» := 9#usize} = .ok (checkpointLanes74 a) := by
  simp [checkpointTable74, checkpointLanes74, Slice.index_usize,
    pair_forest.FOREST_MASTER_ACCOUNT_INDEX, pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX,
    pair_forest.FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX, pair_forest.FOREST_CHECKPOINT_SYSTEM_ACCOUNT_INDEX,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index, List.slice, Slice.eq_iff]

#print axioms checkpoint_table_views74
end AspisRefine.BorrowFix74
end
