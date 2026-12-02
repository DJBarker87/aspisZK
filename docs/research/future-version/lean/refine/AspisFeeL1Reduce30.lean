import AspisFeeL1Defs30
import AspisWithdrawTagFlag26


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem entry_at19 (a : Fin 19 → solana_account_info.AccountInfo) (i : Fin 18) (h : i.val < 16) :
    Slice.index_usize (Entry19 a) (Usize.ofNat i.val (by scalar_tac)) = .ok (V19 a i) := by
  rw [v19_below a i h]
  fin_cases i <;> simp_all [Entry19,Slice.index_usize,Usize.ofNat]

theorem entry_at18 (a : Fin 19 → solana_account_info.AccountInfo) (i : Fin 18) :
    Slice.index_usize (Entry18 (V19 a)) (Usize.ofNat i.val (by scalar_tac)) = .ok (V19 a i) := by
  fin_cases i <;> simp [Entry18,Slice.index_usize,Usize.ofNat]

/-- Loading reads only accounts 0 and 2 (of the first sixteen): the 19-account load is the load
of the 18-entry view. -/
theorem load_reduce19 (pool : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (data : Slice U8) :
    pair_forest.load_terminal_inputs_v1 pool (Entry19 a) data =
      pair_forest.load_terminal_inputs_v1 pool (Entry18 (V19 a)) data := by
  have at0 : Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by simp [Entry19,Slice.index_usize]
  have at2 : Slice.index_usize (Entry19 a) 2#usize = .ok (a 2) := by simp [Entry19,Slice.index_usize]
  have bt0 : Slice.index_usize (Entry18 (V19 a)) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize,V19]
  have bt2 : Slice.index_usize (Entry18 (V19 a)) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize,V19]
  have at1 : Slice.index_usize (Entry19 a) 1#usize = .ok (a 1) := by simp [Entry19,Slice.index_usize]
  have bt1 : Slice.index_usize (Entry18 (V19 a)) 1#usize = .ok (a 1) := by simp [Entry18,Slice.index_usize,V19]
  have w19 : Slice.len (Entry19 a) = 19#usize := by apply UScalar.eq_of_val_eq; simp [Entry19,Slice.len]
  have w18 : Slice.len (Entry18 (V19 a)) = 18#usize := by apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  have e19 : core.slice.Slice.is_empty (Entry19 a) = .ok false := by
    simp [core.slice.Slice.is_empty]; intro h; have := congrArg List.length h; simp [Entry19] at this
  have e18 : core.slice.Slice.is_empty (Entry18 (V19 a)) = .ok false := by
    simp [core.slice.Slice.is_empty]; intro h; have := congrArg List.length h; simp [Entry18] at this
  have l1 : ¬ (19#usize ≤ 1#usize) := by decide
  have l2 : ¬ (19#usize ≤ 2#usize) := by decide
  have m1 : ¬ (18#usize ≤ 1#usize) := by decide
  have m2 : ¬ (18#usize ≤ 2#usize) := by decide
  unfold pair_forest.load_terminal_inputs_v1
  simp only [at0,at1,at2,bt0,bt1,bt2,w19,w18,e19,e18,l1,l2,m1,m2,ite_false,bind_ok]

#print axioms load_reduce19

end AspisRefine.FeeL1
end
