import AspisWithdrawPage20

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

theorem unique_seventeen20 (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (Entry18 a) = .ok (.Ok ()) := by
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
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w18 : Usize.wrapping_add (18#usize) (1#usize) = 19#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  simp [processor.require_unique_accounts,processor.UNIQUE_ACCOUNTS_MAX,
    processor.account_key_or_zero,Entry18,Slice.len,Slice.index_usize,ctor]
  unfold processor.keys_repeat processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,
    unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18])

#print axioms unique_seventeen20
end AspisRefine.BorrowFix20
end
