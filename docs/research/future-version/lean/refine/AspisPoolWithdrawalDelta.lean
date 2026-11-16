import AspisPoolSuccess
import AspisPoolDispatchPlan
import contracts.SdkTypeModels_poolPubkeyEq

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Meaning of the SDK's default inequality under the key-value trust row. -/
theorem key_eq_of_ne_false (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (a b : solana_pubkey.Pubkey)
    (h : core.cmp.PartialEq.ne.trait_default
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b = .ok false) : a = b := by
  classical
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqContract
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey, eqContract, bind_ok] at h
  simpa using h

/-- Every accepted exact-delta check authenticates both decoded token accounts'
amounts, mints and the vault authority. The slices are the CPI read-back data. -/
theorem exact_delta_values
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (p : vault.LegacyWithdrawalTransferPlanV1) (v d : Slice U8)
    (h : vault.validate_exact_withdrawal_delta_v1 accounts p v d = .ok (.Ok ())) :
    ∃ vs ds,
      vault.parse_legacy_token_account_v1 v = .ok (.Ok vs) ∧
      vault.parse_legacy_token_account_v1 d = .ok (.Ok ds) ∧
      vs.mint = p.mint ∧ ds.mint = p.mint ∧ vs.authority = p.authority ∧
      vs.amount = p.vault_after ∧ ds.amount = p.destination_after := by
  unfold vault.validate_exact_withdrawal_delta_v1 at h
  obtain ⟨⟨res,back⟩,hfive,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err e => simp at h
  | Ok five =>
    pool_take
    pool_take
    pool_take
    pool_take
    pool_take
    pool_reject_true
    pool_reject_true
    pool_reject_true
    pool_reject_true
    pool_take
    pool_reject_true
    obtain ⟨vr,hv,h⟩ := bind_ok_inv _ _ _ h
    cases vr with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok vs =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨dr,hd,h⟩ := bind_ok_inv _ _ _ h
      cases dr with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok ds =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        pool_reject_true
        pool_reject_true
        pool_reject_true
        accepted_steps h
        all_goals
          exact ⟨vs,ds,hv,hd,
            key_eq_of_ne_false eqContract _ _ (by assumption),
            key_eq_of_ne_false eqContract _ _ (by assumption),
            key_eq_of_ne_false eqContract _ _ (by assumption),
            by apply UScalar.val_eq_imp; simpa using (show ¬ (vs.amount != p.vault_after) = true from by assumption),
            by apply UScalar.val_eq_imp; simpa using (show ¬ (ds.amount != p.destination_after) = true from by assumption)⟩

#print axioms key_eq_of_ne_false
#print axioms exact_delta_values
end AspisRefine.Pool
