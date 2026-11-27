import AspisPoolRuntimeAcceptance
import AspisPoolPhysicalFrame
import contracts.SdkInstructionBuilders_poolAccountMeta

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- The actual verifier instruction has no writable accounts, derived from all
seven pinned builder calls, rather than assumed from the dispatch name. -/
theorem runtime_acceptance_readonly {R : Type}
    (metaContract : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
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
        program plan.selected_verifier = .ok false ∧
      (∀ key, ¬ instructionWritable
        {program_id := plan.selected_verifier, accounts := metas, data := plan.request_bytes} key) := by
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
  simp only [metaContract.2,Aeneas.Std.lift,bind_ok] at h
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
      | false =>
      refine ⟨_,_,program,data,nextRuntime,hinvoke,hb,?_⟩
      intro key
      simp [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make]


#print axioms runtime_acceptance_readonly
end AspisRefine.Pool
