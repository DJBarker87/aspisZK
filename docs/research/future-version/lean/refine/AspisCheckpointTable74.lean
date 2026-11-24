import AspisCheckpointWire74
import AspisDepositUnique14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix74
open Aeneas Aeneas.Std AspisX2
attribute [local instance] Classical.propDecidable

def checkpointTable74 (a : Fin 12 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9,a 10,a 11] (by scalar_tac)

theorem checkpoint_table_count74 (a : Fin 12 → solana_account_info.AccountInfo) :
    pair_forest.require_exact_account_count (checkpointTable74 a)
      pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT = .ok (.Ok ()) := by
  simp [pair_forest.require_exact_account_count, checkpointTable74, Slice.len,
    pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT]

theorem checkpoint_table_unique74 (a : Fin 12 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (checkpointTable74 a) = .ok (.Ok ()) := by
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
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  simp [processor.require_unique_accounts,processor.UNIQUE_ACCOUNTS_MAX,
    processor.account_key_or_zero,checkpointTable74,Slice.len,Slice.index_usize,ctor]
  unfold processor.keys_repeat processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,
    unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11])

#print axioms checkpoint_table_count74
#print axioms checkpoint_table_unique74
end AspisRefine.BorrowFix74
end
