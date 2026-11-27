import AspisPoolSuccess
import contracts.SdkTypeModels_poolPubkeyEq

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

theorem key_ne_of_eq_false
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq) (a b : solana_pubkey.Pubkey)
    (h : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok false) : a ≠ b := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqContract
  rw [eqContract] at h
  simpa using h

/-- Exact-five accepts only distinct vault/destination keys, and returns the
same input AccountInfos in their original order. -/
theorem withdrawal_five_values
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (five : Array solana_account_info.AccountInfo 5#usize) (back)
    (h : vault.exact_five_withdrawal_accounts accounts = .ok (.Ok five,back)) :
    ∃ m v d a t,
      Slice.index_usize accounts 0#usize = .ok m ∧
      Slice.index_usize accounts 1#usize = .ok v ∧
      Slice.index_usize accounts 2#usize = .ok d ∧
      Slice.index_usize accounts 3#usize = .ok a ∧
      Slice.index_usize accounts 4#usize = .ok t ∧
      five = Array.make 5#usize [m,v,d,a,t] ∧ v.key ≠ d.key := by
  unfold vault.exact_five_withdrawal_accounts at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
    cases he
    refine ⟨_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,by assumption,rfl,?_⟩
    apply key_ne_of_eq_false eqContract
    assumption

#print axioms key_ne_of_eq_false
#print axioms withdrawal_five_values
end AspisRefine.Pool
