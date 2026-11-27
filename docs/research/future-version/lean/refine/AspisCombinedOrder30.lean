import AspisCombinedTerminal30

namespace AspisRefine.Pool.Combined30
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result Logged28
noncomputable section

/-- Successful generic verifier dispatch executes precisely form 6 once. The
instruction and infos are the actual builder results, not reconstructed names. -/
theorem verifier_log_exact {V : Type} (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v after : V)
    (initial out : List (VerifierRecord V))
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier inst)
      plan proof master checkpoint lane registry program checkpoints (v,initial) = .ok (.Ok answer,(after,out))) :
    ∃ ix infos returnedProgram returnedBytes,
      inst.invoke_for_return_data_v1 v ix infos = .ok (.Ok (some (returnedProgram,returnedBytes)),after) ∧
      out = initial ++ [.invoke_for_return_data v after ix infos (.Ok (some (returnedProgram,returnedBytes)))] := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at h
  pool_try
  pool_try
  pool_try
  by_cases hl : Slice.len registry = 2#usize
  case neg =>
    have hn : (Slice.len registry != 2#usize) = true := by simpa using hl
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
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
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
        have hend : nextRuntime = (after,out) := by
          accepted_steps h
          all_goals exact congrArg Prod.snd (Result.ok_injective h)
        rw [hend] at hinvoke
        dsimp only [loggedVerifier] at hinvoke
        obtain ⟨⟨ret,st⟩,hc,he⟩ := bind_ok_inv _ _ _ hinvoke
        dsimp only [Aeneas.Std.uncurry] at he
        have he := Result.ok_injective he
        cases he
        exact ⟨_,_,program,data,hc,rfl⟩

theorem collect_inv {R A S E : Type} (f : Result (A × (S × List E)))
    (record : E → Entry R) (initial out : List (Entry R)) (a : A) (st : S)
    (h : collect f record initial = .ok ((a,st),out)) :
    ∃ calls, f = .ok (a,(st,calls)) ∧ out = initial ++ calls.map record := by
  unfold collect at h
  obtain ⟨⟨a',st',calls⟩,hf,he⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at he
  have he := Result.ok_injective he
  cases he
  exact ⟨calls,hf,rfl⟩

def VerifierSuffix {R : Type} (initial out : List (Entry R)) : Prop :=
  ∃ ix infos returnedProgram returnedBytes,
    account_write.invoke_for_return_data_v1 ix infos = .ok (.Ok (some (returnedProgram,returnedBytes))) ∧
    out = initial ++ [.verifier (.invoke_for_return_data () () ix infos (.Ok (some (returnedProgram,returnedBytes))))]

theorem verifierStage_log {R : Type} (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v v' : Unit)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (initial out : List (Entry R))
    (h : verifierStage plan proof master checkpoint lane registry program checkpoints v initial =
      .ok ((.Ok answer,v'),out)) : VerifierSuffix initial out := by
  unfold verifierStage at h
  obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.verifier initial out (core.result.Result.Ok answer) v' h
  obtain ⟨ix,infos,p,d,hi,ho⟩ := verifier_log_exact _ plan proof master checkpoint lane registry program checkpoints
    v v' [] calls answer hc
  cases v; cases v'
  dsimp only [pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1] at hi
  obtain ⟨ret,hr,he⟩ := bind_ok_inv _ _ _ hi
  have he := Result.ok_injective he
  cases he
  refine ⟨ix,infos,p,d,hr,?_⟩
  simpa only [ho,List.nil_append,List.map_cons,List.map_nil] using hl

macro "trace_steps" h:ident : tactic => `(tactic|
  repeat' first
  | (fail_if_no_progress simp only [StateT.instMonad, Bind.bind, StateT.bind, StateT.pure,
      MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain,
      Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.uncurry] at $h:ident)
  | source_head $h
  | (guard_source_ok $h; solve | (have he := Result.ok_injective $h; cases he))
  | source_try $h
  | (guard_source_bind $h; obtain ⟨x, hx, $h⟩ := bind_ok_inv _ _ _ $h)
  | source_if $h
  | source_match $h
  | contradiction)

theorem dispatchTrace_log {R : Type}
  (pool_program : solana_pubkey.Pubkey)
  (master : solana_account_info.AccountInfo)
  (checkpoint : solana_account_info.AccountInfo)
  (lane : solana_account_info.AccountInfo)
  (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
  (registry_accounts : Slice solana_account_info.AccountInfo)
  (verifier_program : solana_account_info.AccountInfo)
  (proof : solana_account_info.AccountInfo)
  (verifier_checkpoint : Slice solana_account_info.AccountInfo)
  (request :
  aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (current_slot : Std.U64)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (initial out : List (Entry R))
    (h : dispatchTrace pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot initial = .ok (.Ok answer,out)) : VerifierSuffix initial out := by
  unfold dispatchTrace at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    casesm* _ × _
    cases he
    exact verifierStage_log _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)

theorem hostVerify_log {R : Type}
  (self : pair_forest.SolanaPairForestTerminalHostV1)
  (pool_program : solana_pubkey.Pubkey)
  (master : solana_account_info.AccountInfo)
  (checkpoint : solana_account_info.AccountInfo)
  (lane : solana_account_info.AccountInfo)
  (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
  (registry_accounts : Slice solana_account_info.AccountInfo)
  (verifier_program : solana_account_info.AccountInfo)
  (proof : solana_account_info.AccountInfo)
  (verifier_checkpoint : Slice solana_account_info.AccountInfo)
  (request :
  aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (current_slot : Std.U64)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (hostOut : Unit) (initial out : List (Entry R))
    (h : hostVerify self pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot initial = .ok ((.Ok answer,hostOut),out)) : VerifierSuffix initial out := by
  unfold hostVerify at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    casesm* _ × _
    cases he
    exact dispatchTrace_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)

theorem verifyTrace_log {R : Type}
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (inputs : pair_forest.TerminalInputsV1)
  (layout : pair_forest.PairForestSpendLayoutV1) (current_slot : Std.U64)
  (host : Unit)
    (answer : pair_forest.TerminalVerifiedV1) (hostOut : Unit) (initial out : List (Entry R))
    (h : verifyTrace program_id accounts inputs layout current_slot host initial = .ok ((.Ok answer,hostOut),out)) : VerifierSuffix initial out := by
  unfold verifyTrace at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    casesm* _ × _
    cases he
    casesm* core.result.Result _ _
    all_goals simp_all only [Result.ok.injEq, reduceCtorEq,
      core.ops.control_flow.ControlFlow.Continue.injEq]
    all_goals exact hostVerify_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)

#print axioms verifier_log_exact
#print axioms collect_inv
#print axioms verifierStage_log
#print axioms dispatchTrace_log
#print axioms hostVerify_log
#print axioms verifyTrace_log
end
end AspisRefine.Pool.Combined30
