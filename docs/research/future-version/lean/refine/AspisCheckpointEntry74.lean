import AspisCheckpointDecoderRoots73
import contracts.CoreArraySliceOps_poolSharedSliceArrayNe74

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix74
open Aeneas Aeneas.Std AspisX2

theorem checkpoint_count74 (accounts : Slice solana_account_info.AccountInfo)
    (h : Slice.len accounts = pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT) :
    pair_forest.require_exact_account_count accounts
      pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT = .ok (.Ok ()) := by
  simp [pair_forest.require_exact_account_count, h]

theorem checkpoint_instruction74
    (row : AspisContracts.CoreArraySliceOps.poolSharedSliceArrayNe74)
    (wire : Array U8 8#usize)
    (encoded : pair_forest.encode_pair_forest_checkpoint_instruction_v1 = .ok wire) :
    pair_forest.decode_pair_forest_checkpoint_instruction_v1 (Array.to_slice wire) = .ok (.Ok ()) := by
  have cmp : Shared0Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8
      (Array.to_slice wire) wire = .ok false := by
    simpa only [Array.to_slice, Slice.from_val, ne_eq, not_true_eq_false, decide_false] using row (Array.to_slice wire) wire
  simp only [pair_forest.decode_pair_forest_checkpoint_instruction_v1, encoded, bind_tc_eq, bind_ok, cmp, Bool.false_eq_true, if_false]

#print axioms checkpoint_count74
#print axioms checkpoint_instruction74
end AspisRefine.BorrowFix74
end
