import E2EPortHL5NightVerifierCount

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Night
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisE2E.PortH

/-- The verify stage can preserve the input log or append the exact record
of its one returned invocation, including an invocation returning an error. -/
def VerifyDelta (sp : TerminalSpec) {R : Type} (initial out : List (Entry R)) : Prop :=
  out = initial ∨ ∃ ix infos answer,
    sp.vr.invoke_for_return_data_v1 () ix infos = .ok (answer, ()) ∧
    out = initial ++ [.verifier (.invoke_for_return_data () () ix infos answer)]

private theorem verifierStage_delta {R : Type} (sp : TerminalSpec)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v after : Unit)
    (initial out : List (Entry R))
    (answer : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError)
    (h : verifierStageS sp plan proof master checkpoint lane registry program checkpoints v initial =
      .ok ((answer, after), out)) : VerifyDelta sp initial out := by
  obtain ⟨records, run, log⟩ := collect_inv _ _ _ _ _ _ h
  cases v
  cases after
  rcases verifier_dispatch_log sp.vr plan proof master checkpoint lane registry program checkpoints
    () () [] records answer run with empty | ⟨ix, infos, result, called, recordsEq⟩
  · exact Or.inl (by simp only [log, empty, List.map_nil, List.append_nil])
  · exact Or.inr ⟨ix, infos, result, called, by simp only [log, recordsEq, List.nil_append,
      List.map_cons, List.map_nil]⟩

private theorem dispatchTrace_delta {R : Type} (sp : TerminalSpec)
    (pool : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry : Slice solana_account_info.AccountInfo)
    (program proof : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (slot : U64) (initial out : List (Entry R))
    (answer : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError)
    (h : dispatchTraceS sp pool master checkpoint lane policy registry program proof checkpoints
      request slot initial = .ok (answer, out)) : VerifyDelta sp initial out := by
  unfold dispatchTraceS at h
  trace_steps h
  all_goals first
  | exact Or.inl (congrArg Prod.snd (Result.ok_injective h)).symm
  | cases Result.ok_injective h
    exact verifierStage_delta sp _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)

private theorem hostVerify_delta {R : Type} (sp : TerminalSpec)
    (self : pair_forest.SolanaPairForestTerminalHostV1) (pool : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry : Slice solana_account_info.AccountInfo)
    (program proof : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (slot : U64) (initial out : List (Entry R))
    (answer : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError)
    (after : pair_forest.SolanaPairForestTerminalHostV1)
    (h : hostVerifyS sp self pool master checkpoint lane policy registry program proof checkpoints
      request slot initial = .ok ((answer, after), out)) : VerifyDelta sp initial out := by
  unfold hostVerifyS at h
  trace_steps h
  cases Result.ok_injective h
  exact dispatchTrace_delta sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)

/-- Both translated checkpoint-layout branches preserve the same
zero-or-one verifier invocation property for all returned results. -/
theorem verifyTrace_delta {R : Type} (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (slot : U64) (host after : Unit)
    (initial out : List (Entry R))
    (answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError)
    (h : verifyTraceS sp pool accounts inputs layout slot host initial = .ok ((answer, after), out)) :
    VerifyDelta sp initial out := by
  unfold verifyTraceS at h
  trace_steps h
  all_goals
    try casesm* _ × _
    cases Result.ok_injective h
    exact hostVerify_delta sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)

#print axioms verifyTrace_delta

end AspisE2E.PortH.L5.Night
