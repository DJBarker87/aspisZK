import E2EPortHNightSharedTerminalPrefix
import E2EPortH1Chain

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisRefine
open AspisRefine.Payment AspisRefine.Stage2
open AspisRefine.Pool AspisRefine.Pool.Logged28
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisE2E.PortH AspisV8R19.MemoizedProgramLaw

-- The dispatch inversion follows the source cases of E2EPortHL5NightVerifierCount
-- and E2EPortHL5NightVerifyStage. It is checked here against the G1 pin.
private theorem logged_invocation_shape {V : Type}
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (v after : V) (initial out : List (VerifierRecord V))
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (result : ReturnData × (V × List (VerifierRecord V)))
    (h : (loggedVerifier inst).invoke_for_return_data_v1 (v, initial) ix infos = .ok result)
    (state : result.2 = (after, out)) :
    ∃ ix infos ret, inst.invoke_for_return_data_v1 v ix infos = .ok (ret, after) ∧
      out = initial ++ [.invoke_for_return_data v after ix infos ret] := by
  unfold loggedVerifier at h
  obtain ⟨⟨ret, next⟩, called, h⟩ := bind_ok_inv _ _ _ h
  have eq := Result.ok_injective h
  subst result
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj state
  exact ⟨ix, infos, ret, called, rfl⟩

/-- Every returned result of the translated verifier dispatch carries either
the incoming log or that log followed by its one verifier invocation. A
returned ProgramError can occur even after the invocation is logged. -/
private theorem verifier_dispatch_log {V : Type}
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v after : V)
    (initial out : List (VerifierRecord V))
    (answer : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier inst)
      plan proof master checkpoint lane registry program checkpoints (v, initial) =
      .ok (answer, (after, out))) :
    out = initial ∨ ∃ ix infos ret,
      inst.invoke_for_return_data_v1 v ix infos = .ok (ret, after) ∧
      out = initial ++ [.invoke_for_return_data v after ix infos ret] := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at h
  accepted_steps h
  all_goals first
  | exact Or.inl (congrArg (fun p => p.2.2) (Result.ok_injective h)).symm
  | have state := congrArg Prod.snd (Result.ok_injective h)
    exact Or.inr (logged_invocation_shape inst v after initial out _ _ _ (by assumption) state)

/-- The verify stage can preserve the input log or append the exact record
of its one returned invocation, including an invocation returning an error. -/
private def VerifyDelta (sp : TerminalSpec) {R : Type} (initial out : List (Entry R)) : Prop :=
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
private theorem verifyTrace_delta {R : Type} (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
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

/-- If the host cannot return from an invocation, a returning verification
stage has preserved the prepared log exactly. -/
theorem verifyTrace32_no_returning_host {R : Type} (sp : TerminalSpec)
    (blocked : ∀ ix infos ret, sp.vr.invoke_for_return_data_v1 () ix infos ≠ .ok (ret, ()))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (host after : Unit) (before out : List (Entry32 R))
    (answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError)
    (run : verifyTrace32S sp pool accounts inputs layout slot host before =
      .ok ((answer, after), out)) : out = before := by
  obtain ⟨log, run30, logEq⟩ := liftTrace30_inv _ before out _ run
  rcases verifyTrace_delta sp pool accounts inputs layout slot host after
      [] log answer run30 with empty | ⟨ix, infos, ret, called, _⟩
  · simpa only [empty, List.map_nil, List.append_nil] using logEq
  · exact False.elim (blocked ix infos ret called)

/-- Every returned verify stage either leaves the prepared log intact or
appends one invocation on the exact Stage2 snapshot. The observed outcome
is replayed through the same result adapter for both acceptance and rejection. -/
theorem verifyTrace32_observed_delta {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (host after : Unit) (before out : List (Entry32 R))
    (answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError)
    (run : verifyTrace32S (oracleSpec dc lc H) pool accounts inputs layout slot host before =
      .ok ((answer, after), out)) :
    out = before ∨ ∃ ix infos ret owned clock,
      out = before ++ [.verifier (.invoke_for_return_data () () ix infos ret)] ∧
      out[before.length]? = some (.verifier (.invoke_for_return_data () () ix infos ret)) ∧
      paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
      observedReply ix.program_id
        (observed (dig H) ⟨ix.program_id, owned, ix.data.slice, clock⟩) = .ok (ret, ()) := by
  obtain ⟨log, run30, logEq⟩ := liftTrace30_inv _ before out _ run
  rcases verifyTrace_delta (oracleSpec dc lc H) pool accounts inputs layout slot host after
    [] log answer run30 with empty | ⟨ix, infos, ret, called, records⟩
  · exact Or.inl (by simpa only [empty, List.map_nil, List.append_nil] using logEq)
  · rw [verifier_reply_observed] at called
    obtain ⟨⟨owned, clock⟩, snapshot, reply⟩ := bind_ok_inv _ _ _ called
    have outEq : out = before ++ [.verifier (.invoke_for_return_data () () ix infos ret)] := by
      simpa only [records, List.nil_append, List.map_cons, List.map_nil, liftEntry30] using logEq
    refine Or.inr ⟨ix, infos, ret, owned, clock, outEq, ?_, snapshot, reply⟩
    rw [outEq, List.getElem?_append_right (by rfl), Nat.sub_self]
    rfl

#print axioms verifyTrace32_no_returning_host
#print axioms verifyTrace32_observed_delta

end AspisE2E.PortH.Night.Sha
