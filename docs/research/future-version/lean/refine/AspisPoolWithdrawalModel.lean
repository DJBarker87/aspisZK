import AspisPoolWithdrawalAccounts
import AspisPoolWithdrawalDelta
import AspisPoolPlannedPayment
import AspisPayoutModel

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- The accepted delta check's addresses are distinct, as required by a
single address-indexed payout World. Derived from actual source checks. -/
theorem delta_keys_distinct
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (p : vault.LegacyWithdrawalTransferPlanV1) (v d : Slice U8)
    (h : vault.validate_exact_withdrawal_delta_v1 accounts p v d = .ok (.Ok ())) :
    p.vault ≠ p.destination := by
  unfold vault.validate_exact_withdrawal_delta_v1 at h
  obtain ⟨⟨res,back⟩,hf,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err e => simp at h
  | Ok five =>
    obtain ⟨mint,va,da,authority,token,_,_,_,_,_,he,distinct⟩ :=
      withdrawal_five_values eqContract accounts five back hf
    subst five
    simp [Array.index_usize,Array.make] at h
    accepted_steps h
    all_goals
      have hv : va.key = p.vault := key_eq_of_ne_false eqContract _ _ (by assumption)
      have hd : da.key = p.destination := key_eq_of_ne_false eqContract _ _ (by assumption)
      rw [← hv,← hd]
      exact distinct

def payoutPlan (p : vault.LegacyWithdrawalTransferPlanV1) : AspisPayout.Plan solana_pubkey.Pubkey :=
  ⟨⟨p.mint,p.vault,p.destination,p.authority⟩,p.amount.val,p.vault_after.val,p.destination_after.val⟩

def tokenView (s : vault.LegacyTokenAccountV1) : AspisPayout.TokenAccount solana_pubkey.Pubkey :=
  ⟨s.mint,s.authority,s.amount.val,0⟩

/-- Two-address observation, preserving arbitrary background elsewhere.
The ignored token fields are erased by tokenView; no runtime frame claim is
made by constructing this observation. -/
noncomputable def twoTokenView (p : vault.LegacyWithdrawalTransferPlanV1)
    (v d : AspisPayout.TokenAccount solana_pubkey.Pubkey)
    (background : AspisPayout.World solana_pubkey.Pubkey) : AspisPayout.World solana_pubkey.Pubkey := by
  classical
  exact fun key => if key = p.vault then some v else if key = p.destination then some d else background key

/-- Source exact-delta validation refines the unchanged payout-model DeltaOk
on the actual parsed CPI read-back observations. -/
theorem delta_refines_model
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (p : vault.LegacyWithdrawalTransferPlanV1) (v d : Slice U8)
    (background : AspisPayout.World solana_pubkey.Pubkey)
    (h : vault.validate_exact_withdrawal_delta_v1 accounts p v d = .ok (.Ok ())) :
    ∃ vs ds,
      vault.parse_legacy_token_account_v1 v = .ok (.Ok vs) ∧
      vault.parse_legacy_token_account_v1 d = .ok (.Ok ds) ∧
      AspisPayout.DeltaOk (payoutPlan p) (twoTokenView p (tokenView vs) (tokenView ds) background) := by
  classical
  have distinct := delta_keys_distinct eqContract accounts p v d h
  obtain ⟨vs,ds,hv,hd,hm,hdm,ha,hva,hda⟩ := exact_delta_values eqContract accounts p v d h
  refine ⟨vs,ds,hv,hd,?_⟩
  simp [AspisPayout.DeltaOk,payoutPlan,twoTokenView,tokenView,Ne.symm distinct,hm,hdm,ha,hva,hda]

#print axioms delta_keys_distinct
#print axioms delta_refines_model
end AspisRefine.Pool
