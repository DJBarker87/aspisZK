import E2EHarvestIdentify
import E2EHarvestReportCampaign
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.RuntimeNP
open AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

variable (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : PoolV1PairForestTerminalRequestV1) (current_slot : U64)


theorem with_bytes_selection (bytes : alloc.vec.Vec U8)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (h : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot bytes = .ok (.Ok plan)) :
    pair_forest_dispatch.proof_transport_verifier verifier_program proof verifier_checkpoint =
      .ok (.Ok plan.selected_verifier) := by
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1 at h
  pool_take
  pool_reject_true
  pool_try
  have chosen := hres
  pool_try
  pool_try
  pool_take
  pool_try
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
  exact chosen

theorem plan_selection (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (h : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot = .ok (.Ok plan)) :
    pair_forest_dispatch.proof_transport_verifier verifier_program proof verifier_checkpoint =
      .ok (.Ok plan.selected_verifier) := by
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 at h
  obtain ⟨r, he, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once] at h
  | Ok b =>
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, Aeneas.Std.lift] at h
    obtain ⟨bytes, hb, h⟩ := bind_ok_inv _ _ _ h
    exact with_bytes_selection _ _ _ _ _ _ _ _ _ _ _ _ _ h

theorem plan_slot_unique (other : U64)
    (p q : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (hp : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot = .ok (.Ok p))
    (hq : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request other = .ok (.Ok q)) : p = q := by
  have a := plan_selection _ _ _ _ _ _ _ _ _ _ _ _ hp
  have b := plan_selection _ _ _ _ _ _ _ _ _ _ _ _ hq
  have id := core.result.Result.Ok.inj (Result.ok_injective (a.symm.trans b))
  obtain ⟨x,hx,vx⟩ := plan_encodes_request _ _ _ _ _ _ _ _ _ _ _ _ hp
  obtain ⟨y,hy,vy⟩ := plan_encodes_request _ _ _ _ _ _ _ _ _ _ _ _ hq
  have same := core.result.Result.Ok.inj (Result.ok_injective (hx.symm.trans hy))
  subst y
  have bytes := Result.ok_injective (vx.symm.trans vy)
  cases p; cases q
  exact congrArg₂ pair_forest_dispatch.PlannedPairForestDispatchV1.mk id bytes

#print axioms plan_slot_unique
end AspisE2E.PortH.RuntimeNP
