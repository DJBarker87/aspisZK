import AspisPoolRuntimeAcceptance

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- Exactly what the source loader test establishes. Loader ids are opaque
SDK constants of record; this theorem does not evaluate or identify them. -/
theorem supported_loader_cases
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (owner : solana_pubkey.Pubkey)
    (h : pair_forest_dispatch.supported_loader owner = .ok true) :
    (∃ loader, solana_sdk_ids.bpf_loader.id = .ok loader ∧ owner = loader) ∨
    (∃ loader, solana_sdk_ids.bpf_loader_upgradeable.id = .ok loader ∧ owner = loader) ∨
    (∃ loader, solana_sdk_ids.loader_v4.id = .ok loader ∧ owner = loader) := by
  classical
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqContract
  unfold pair_forest_dispatch.supported_loader at h
  obtain ⟨id0,hi0,h⟩ := bind_ok_inv _ _ _ h
  rw [eqContract] at h
  simp only [bind_ok] at h
  split at h
  · exact Or.inl ⟨id0,hi0,of_decide_eq_true (by assumption)⟩
  · obtain ⟨id1,hi1,h⟩ := bind_ok_inv _ _ _ h
    rw [eqContract] at h
    simp only [bind_ok] at h
    split at h
    · exact Or.inr (Or.inl ⟨id1,hi1,of_decide_eq_true (by assumption)⟩)
    · obtain ⟨id2,hi2,h⟩ := bind_ok_inv _ _ _ h
      rw [eqContract] at h
      have he := Result.ok_injective h
      exact Or.inr (Or.inr ⟨id2,hi2,of_decide_eq_true he⟩)

/-- A selected executable readonly non-signer account owned by a supported
loader. No statement about ELF bytes, deployment slot or upgrade authority. -/
theorem verifier_program_checks
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (account : solana_account_info.AccountInfo) (selected : solana_pubkey.Pubkey)
    (h : pair_forest_dispatch.require_verifier_program account selected = .ok (.Ok ())) :
    account.key = selected ∧ account.executable = true ∧
    account.is_signer = false ∧ account.is_writable = false ∧
    pair_forest_dispatch.supported_loader account.owner = .ok true := by
  classical
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqContract
  unfold pair_forest_dispatch.require_verifier_program at h
  obtain ⟨ne,hne,h⟩ := bind_ok_inv _ _ _ h
  cases ne with
  | true =>
    simp only [ite_true] at h
    obtain ⟨e,_,h⟩ := bind_ok_inv _ _ _ h
    simp at h
  | false =>
    have hk : account.key = selected := by
      by_contra hn
      simp [core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.trait_default,
        core.cmp.PartialEq.ne.default,eqContract,hn] at hne
    simp only [Bool.false_eq_true,ite_false] at h
    cases he : account.executable <;> simp only [he,Bool.false_eq_true,ite_true,ite_false] at h
    · obtain ⟨e,_,h⟩ := bind_ok_inv _ _ _ h; simp at h
    · cases hs : account.is_signer <;> simp only [hs,Bool.false_eq_true,ite_true,ite_false] at h
      · cases hw : account.is_writable <;> simp only [hw,Bool.false_eq_true,ite_true,ite_false] at h
        · obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
          cases b with
          | false =>
            simp only [Bool.false_eq_true,ite_false] at h
            obtain ⟨e,_,h⟩ := bind_ok_inv _ _ _ h; simp at h
          | true => exact ⟨hk,rfl,rfl,rfl,hb⟩
        · obtain ⟨e,_,h⟩ := bind_ok_inv _ _ _ h; simp at h
      · obtain ⟨e,_,h⟩ := bind_ok_inv _ _ _ h; simp at h

#print axioms supported_loader_cases
#print axioms verifier_program_checks
end AspisRefine.Payment
end
