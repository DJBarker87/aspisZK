import AspisPoolDispatchPlan
import contracts.RuntimeCpi_RuntimeReturnData_invokeForReturnData
import contracts.SdkTypeModels_poolPubkeyEq

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

set_option hygiene false in
macro "pool_clone" : tactic => `(tactic|
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h)

/-- Success requires a successful invocation carrying the plan's exact request
vector, with present return data that passed the actual program-id comparison. -/
theorem runtime_acceptance_call {R : Type}
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (runtime runtimeOut : R) (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 inst plan proof
      master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime =
        .ok (.Ok authenticated, runtimeOut)) :
    ∃ metas infos program data nextRuntime,
      inst.invoke_for_return_data_v1 runtime
        {program_id := plan.selected_verifier, accounts := metas, data := plan.request_bytes} infos =
          .ok (.Ok (some (program,data)),nextRuntime) ∧
      core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
        program plan.selected_verifier = .ok false := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at h
  pool_try
  pool_try
  pool_try
  by_cases hl : Slice.len registry_accounts = 2#usize
  case neg =>
    have hn : (Slice.len registry_accounts != 2#usize) = true := by simpa using hl
    simp only [hn, ite_true] at h
    split at h <;> simp at h
  simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  try simp only [Aeneas.Std.lift, bind_ok] at h
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  try simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨⟨returned,nextRuntime⟩,hinvoke,h⟩ := bind_ok_inv _ _ _ h
  try dsimp only [Aeneas.Std.uncurry] at h
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok returned =>
    try dsimp only [Aeneas.Std.uncurry] at h
    try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    cases returned with
    | none =>
      try dsimp only [Aeneas.Std.uncurry] at h
      pool_take
      simp at h
    | some value =>
      rcases value with ⟨program,data⟩
      try dsimp only [Aeneas.Std.uncurry] at h
      obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
      cases b with
      | true =>
        simp only [ite_true] at h
        pool_take
        simp at h
      | false => exact ⟨_,_,program,data,nextRuntime,hinvoke,hb⟩

/-- For the concrete SDK runtime, the same event is a successful callee
execution from a cleared return-data cell, attributed to the selected verifier. -/
theorem solana_runtime_acceptance
    (invoke : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (runtime runtimeOut : pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1)
    (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      plan proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime =
        .ok (.Ok authenticated,runtimeOut)) :
    ∃ metas infos data,
      invoke {program_id := plan.selected_verifier, accounts := metas, data := plan.request_bytes}
        infos none = .ok (.Ok (some (plan.selected_verifier,data))) := by
  obtain ⟨metas,infos,program,data,nextRuntime,hinvoke,hne⟩ :=
    runtime_acceptance_call _ plan proof master checkpoint lane registry_accounts
      verifier_program verifier_checkpoint runtime runtimeOut authenticated h
  have heq : program = plan.selected_verifier := by
    by_contra hnot
    unfold AspisContracts.SdkTypeModels.poolPubkeyEq at hpub
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      hpub, hnot] at hne
  subst program
  unfold pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1 at hinvoke
  obtain ⟨r,hr,hpair⟩ := bind_ok_inv _ _ _ hinvoke
  have hp := congrArg Prod.fst (Result.ok_injective hpair)
  simp only at hp
  rw [hp] at hr
  unfold AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData at hboundary
  exact ⟨metas,infos,data,by simpa only [hboundary] using hr⟩

#print axioms runtime_acceptance_call
#print axioms solana_runtime_acceptance
end AspisRefine.Pool
