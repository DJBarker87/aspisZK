import AspisCheckpointZeroed78
import AspisCheckpointTableViews74

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix78
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix74
attribute [local instance] Classical.propDecidable

theorem checkpoint_alias_free78 (a : Fin 12 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    pair_forest.require_alias_free (a 0) (checkpointLanes74 a) (a 9) = .ok (.Ok ()) := by
  obtain ⟨zero,ctor,_⟩ := bytesRow.2 (Array.repeat 32#usize (0#u8))
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w0 : Usize.wrapping_add (0#usize) (1#usize) = 1#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w1 : Usize.wrapping_add (1#usize) (1#usize) = 2#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w82 : Usize.wrapping_add (8#usize) (2#usize) = 10#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  simp [pair_forest.require_alias_free, pair_forest.lane_keys_alias,
    processor.account_key_or_zero, checkpointLanes74, Slice.len, Slice.index_usize, ctor,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
    Array.index_usize, Array.make_val, w82, lift, bind_tc_eq]
  have size : 10 < Usize.size := by simpa only [Usize.size,UScalar.size,UScalar.ofNatCore_val_eq, UScalarTy.Usize_numBits_eq, Usize.numBits] using (10#usize).hSize
  unfold processor.keys_repeat processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,
    unique.eq_iff, Nat.mod_eq_of_lt size, lift,bind_tc_eq,Array.index_usize,Array.make_val,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9])

#print axioms checkpoint_alias_free78
end AspisRefine.BorrowFix78
end
