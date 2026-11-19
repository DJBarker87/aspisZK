import AspisWithdrawPage20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def UniqueKeys20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey) :
    Array solana_pubkey.Pubkey 18#usize :=
  Array.make 18#usize [(a 0).key,(a 1).key,(a 2).key,(a 3).key,(a 4).key,(a 5).key,(a 6).key,(a 7).key,(a 8).key,(a 9).key,(a 10).key,(a 11).key,(a 12).key,(a 13).key,(a 14).key,(a 15).key,(a 16).key,zero]

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row17_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (17#usize) (18#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w17])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row16_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (16#usize) (17#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w16,w17,scan_row17_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row15_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (15#usize) (16#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w15,w16,w17,scan_row16_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row14_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (14#usize) (15#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w14,w15,w16,w17,scan_row15_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row13_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (13#usize) (14#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w13,w14,w15,w16,w17,scan_row14_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row12_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (12#usize) (13#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w12,w13,w14,w15,w16,w17,scan_row13_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row11_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (11#usize) (12#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w11,w12,w13,w14,w15,w16,w17,scan_row12_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row10_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (10#usize) (11#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w10,w11,w12,w13,w14,w15,w16,w17,scan_row11_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row9_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (9#usize) (10#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row10_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row8_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (8#usize) (9#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row9_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row7_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (7#usize) (8#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row8_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row6_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (6#usize) (7#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row7_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row5_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (5#usize) (6#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row6_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row4_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (4#usize) (5#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row5_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row3_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (3#usize) (4#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row4_20 a zero unique eqRow])

/-- One symbolic row of the seventeen-key scan. -/
theorem scan_row2_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (2#usize) (3#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w2 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize :=
    usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row3_20 a zero unique eqRow])

-- One symbolic row of the seventeen-key scan.
-- The bounded row traverses seventeen symbolic key positions; no byte or hash reduction.
set_option maxHeartbeats 400000 in
theorem scan_row1_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (1#usize) (2#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w1 : Usize.wrapping_add (1#usize) (1#usize) = 2#usize :=
    usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize :=
    usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row2_20 a zero unique eqRow])

-- One symbolic row of the seventeen-key scan.
-- The bounded row traverses seventeen symbolic key positions; no byte or hash reduction.
set_option maxHeartbeats 400000 in
theorem scan_row0_20 (a : Fin 17 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    processor.keys_repeat_loop (UniqueKeys20 a zero) (17#usize) false (0#usize) (1#usize) = .ok false := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w0 : Usize.wrapping_add (0#usize) (1#usize) = 1#usize :=
    usize_add_eq _ _ _ (by decide)
  have w1 : Usize.wrapping_add (1#usize) (1#usize) = 2#usize :=
    usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize :=
    usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize :=
    usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w10 : Usize.wrapping_add (10#usize) (1#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w11 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize :=
    usize_add_eq _ _ _ (by decide)
  have w12 : Usize.wrapping_add (12#usize) (1#usize) = 13#usize :=
    usize_add_eq _ _ _ (by decide)
  have w13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize :=
    usize_add_eq _ _ _ (by decide)
  have w14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize :=
    usize_add_eq _ _ _ (by decide)
  have w15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  unfold processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,UniqueKeys20,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,scan_row1_20 a zero unique eqRow])

theorem unique_seventeen20 (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (Entry18 a) = .ok (.Ok ()) := by
  obtain ⟨zero,ctor,_⟩ := bytesRow.2 (Array.repeat 32#usize (0#u8))
  have scan := scan_row0_20 a zero unique eqRow
  unfold UniqueKeys20 at scan
  have count : Slice.len (Entry18 a) = 17#usize := by
    apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  unfold processor.require_unique_accounts
  rw [count]
  simp [processor.keys_repeat,processor.UNIQUE_ACCOUNTS_MAX,
    processor.account_key_or_zero,Entry18,Slice.len,Slice.index_usize,ctor,scan]

#print axioms scan_row0_20
#print axioms scan_row1_20
#print axioms scan_row2_20
#print axioms scan_row3_20
#print axioms scan_row4_20
#print axioms scan_row5_20
#print axioms scan_row6_20
#print axioms scan_row7_20
#print axioms scan_row8_20
#print axioms scan_row9_20
#print axioms scan_row10_20
#print axioms scan_row11_20
#print axioms scan_row12_20
#print axioms scan_row13_20
#print axioms scan_row14_20
#print axioms scan_row15_20
#print axioms scan_row16_20
#print axioms scan_row17_20
#print axioms unique_seventeen20
end AspisRefine.BorrowFix20
end
