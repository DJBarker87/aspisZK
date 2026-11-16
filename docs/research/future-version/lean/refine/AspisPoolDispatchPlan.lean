import AspisPoolPayoutCodec

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

/- Focused source-plumbing tactics, used at known source call positions. -/
set_option hygiene false in
macro "pool_take" : tactic => `(tactic| obtain ⟨x, hx, h⟩ := bind_ok_inv _ _ _ h)

set_option hygiene false in
macro "pool_try" : tactic => `(tactic| (
  obtain ⟨res, hres, h⟩ := bind_ok_inv _ _ _ h
  cases res
  case Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h))

set_option hygiene false in
macro "pool_reject_true" : tactic => `(tactic| (
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b
  case true =>
    simp only [ite_true] at h
    first
    | (solve | simp at h)
    | (obtain ⟨pe, hpe, h⟩ := bind_ok_inv _ _ _ h; simp at h)
  simp only [Bool.false_eq_true, ite_false] at h))

set_option hygiene false in
macro "pool_reject_false" : tactic => `(tactic| (
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b
  case false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨pe, hpe, h⟩ := bind_ok_inv _ _ _ h
    simp at h
  simp only [ite_true] at h))

variable (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : PoolV1PairForestTerminalRequestV1) (current_slot : U64)

/-- Every successful planner result retains its exact input request vector. -/
theorem plan_with_bytes_retains (bytes : alloc.vec.Vec U8)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (h : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot bytes = .ok (.Ok plan)) :
    plan.request_bytes = bytes := by
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1 at h
  pool_take
  pool_reject_true
  pool_try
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
  rfl

/-- Successful planning necessarily called the actual request encoder and then
passed exactly its byte vector to the authenticated planning helper. -/
theorem plan_encodes_request (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (h : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot = .ok (.Ok plan)) :
    ∃ b : Array U8 320#usize,
      encode_pool_v1_pair_forest_terminal_request_v1 request = .ok (.Ok b) ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice b) = .ok plan.request_bytes := by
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
    have hp := plan_with_bytes_retains pool_program master checkpoint lane policy registry_accounts
      verifier_program proof verifier_checkpoint request current_slot bytes plan h
    exact ⟨b,he,by simpa only [hp] using hb⟩

#print axioms plan_with_bytes_retains
#print axioms plan_encodes_request
end AspisRefine.Pool
