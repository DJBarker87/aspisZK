import AspisPaymentRegistryRead
import AspisPaymentIdentity
import AspisPaymentCpiCall

set_option autoImplicit false
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open aspis_statement.pool_v1.pair_forest_terminal

/-- The planner's selected key and the checked program account have the id
actually decoded from registry account one. No identity premise is assumed. -/
theorem planned_registry_id
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okContract : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : PoolV1PairForestTerminalRequestV1) (current_slot : U64)
    (bytes : alloc.vec.Vec U8) (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (h : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot bytes = .ok (.Ok plan)) :
    ∃ id, solana_pubkey.Pubkey.to_bytes plan.selected_verifier = .ok id ∧
      solana_pubkey.Pubkey.to_bytes verifier_program.key = .ok id ∧
      registryEntryRead registry_accounts id := by
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1 at h
  pool_take
  pool_reject_true
  pool_try
  rename_i selected
  pool_try
  rename_i unit
  cases unit
  have hk := (verifier_program_checks eqContract verifier_program selected hres).1
  pool_try
  obtain ⟨id,hid,h⟩ := bind_ok_inv _ _ _ h
  pool_try
  rename_i auth
  have hread := registry_selection_read okContract master.key policy registry_accounts
    {verifier_program := id,profile_binding := request.verifier_profile,
     release_binding := request.verifier_release,
     statement_version := POOL_V1_PAIR_FOREST_TERMINAL_VERSION} current_slot auth hres
  change registryEntryRead registry_accounts id at hread
  pool_reject_false
  pool_take
  pool_reject_false
  pool_reject_true
  pool_reject_true
  pool_reject_true
  pool_reject_true
  pool_reject_true
  pool_reject_true
  pool_reject_true
  cases hf : master.executable
  case true => simp [hf] at h
  simp only [hf, Bool.false_eq_true, ite_false] at h
  cases hf : master.is_signer
  case true => simp [hf] at h
  simp only [hf, Bool.false_eq_true, ite_false] at h
  pool_reject_true
  cases hf : checkpoint.executable
  case true => simp [hf] at h
  simp only [hf, Bool.false_eq_true, ite_false] at h
  cases hf : checkpoint.is_signer
  case true => simp [hf] at h
  simp only [hf, Bool.false_eq_true, ite_false] at h
  pool_reject_true
  cases hf : lane.executable
  case true => simp [hf] at h
  simp only [hf, Bool.false_eq_true, ite_false] at h
  cases hf : lane.is_signer
  case true => simp [hf] at h
  simp only [hf, Bool.false_eq_true, ite_false] at h
  have he := core.result.Result.Ok.inj (Result.ok_injective h)
  cases he
  exact ⟨id,hid,hk.symm ▸ hid,hread⟩

#print axioms planned_registry_id
end AspisRefine.Payment
