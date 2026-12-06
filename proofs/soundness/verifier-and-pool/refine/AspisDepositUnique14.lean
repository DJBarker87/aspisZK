import AspisDepositSelect14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix12
attribute [local instance] Classical.propDecidable

theorem unique_eight14 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (EntrySlice10 a) = .ok (.Ok ()) := by
  obtain ⟨zero,ctor,_⟩ := bytesRow.2 (Array.repeat 32#usize (0#u8))
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w0 : Usize.wrapping_add (0#usize) (1#usize) = 1#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w1 : Usize.wrapping_add (1#usize) (1#usize) = 2#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  simp [processor.require_unique_accounts,processor.UNIQUE_ACCOUNTS_MAX,
    processor.account_key_or_zero,EntrySlice10,Slice.len,Slice.index_usize,ctor]
  unfold processor.keys_repeat processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,
    unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9])

#print axioms unique_eight14
end AspisRefine.BorrowFix14
end
