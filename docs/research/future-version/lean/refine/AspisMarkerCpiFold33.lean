import AspisMarkerCreationFold32
import AspisPoolVerifierReadonly
import AspisPoolLoggedCalls28
import AspisPoolInstructionFrame

noncomputable section
namespace AspisRefine.State.MarkerFold33
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

 theorem fold_append {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (before : PhysicalAccountState)
    (xs ys : List (Entry R)) :
    fold u s v w before (xs ++ ys) = fold u s v w (fold u s v w before xs) ys :=
  List.foldl_append

theorem verifier_readonly_log {V : Type} (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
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
      out = initial ++ [.invoke_for_return_data v after ix infos (.Ok (some (returnedProgram,returnedBytes)))] ∧
      (∀ key, ¬ instructionWritable ix key) := by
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
  simp only [metas.2,Aeneas.Std.lift,bind_ok] at h
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  try simp only [Aeneas.Std.lift,bind_ok] at h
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
        refine ⟨_,_,program,data,hc,rfl,?_⟩
        intro key
        simp [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make]

def ReadonlySuffix {R : Type} (initial out : List (Entry R)) : Prop :=
  ∃ ix infos returnedProgram returnedBytes,
    account_write.invoke_for_return_data_v1 ix infos = .ok (.Ok (some (returnedProgram,returnedBytes))) ∧
    out = initial ++ [.verifier (.invoke_for_return_data () () ix infos (.Ok (some (returnedProgram,returnedBytes))))] ∧
    (∀ key, ¬ instructionWritable ix key)

theorem verifierStage_readonly {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v v' : Unit)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (initial out : List (Entry R))
    (h : verifierStage plan proof master checkpoint lane registry program checkpoints v initial =
      .ok ((.Ok answer,v'),out)) : ReadonlySuffix initial out := by
  unfold verifierStage at h
  obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.verifier initial out (core.result.Result.Ok answer) v' h
  obtain ⟨ix,infos,p,d,hi,ho,readonly⟩ := verifier_readonly_log metas _ plan proof master checkpoint lane registry program checkpoints
    v v' [] calls answer hc
  cases v; cases v'
  dsimp only [pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1] at hi
  obtain ⟨ret,hr,he⟩ := bind_ok_inv _ _ _ hi
  have he := Result.ok_injective he
  cases he
  refine ⟨ix,infos,p,d,hr,?_,readonly⟩
  simpa only [ho,List.nil_append,List.map_cons,List.map_nil] using hl

theorem dispatchTrace_readonly {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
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
    (h : dispatchTrace pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot initial = .ok (.Ok answer,out)) : ReadonlySuffix initial out := by
  unfold dispatchTrace at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    casesm* _ × _
    cases he
    exact verifierStage_readonly metas _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)

theorem hostVerify_readonly {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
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
    (h : hostVerify self pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot initial = .ok ((.Ok answer,hostOut),out)) : ReadonlySuffix initial out := by
  unfold hostVerify at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    casesm* _ × _
    cases he
    exact dispatchTrace_readonly metas _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)

theorem verifyTrace_readonly {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (inputs : pair_forest.TerminalInputsV1)
  (layout : pair_forest.PairForestSpendLayoutV1) (current_slot : Std.U64)
  (host : Unit)
    (answer : pair_forest.TerminalVerifiedV1) (hostOut : Unit) (initial out : List (Entry R))
    (h : verifyTrace program_id accounts inputs layout current_slot host initial = .ok ((.Ok answer,hostOut),out)) : ReadonlySuffix initial out := by
  unfold verifyTrace at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    casesm* _ × _
    cases he
    casesm* core.result.Result _ _
    all_goals simp_all only [Result.ok.injEq, reduceCtorEq,
      core.ops.control_flow.ControlFlow.Continue.injEq]
    all_goals exact hostVerify_readonly metas _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)


/-- The actual form-6 suffix leaves the complete predecessor state unchanged. -/
theorem verifier_fold {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (invoke : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (frame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (host after : Unit) (verified : pair_forest.TerminalVerifiedV1)
    (initial out : List (Entry R))
    (h : verifyTrace program accounts inputs layout slot host initial = .ok ((.Ok verified,after),out)) :
    fold u s v w before out = fold u s v w before initial := by
  obtain ⟨ix,infos,p,d,hi,hl,readonly⟩ := verifyTrace_readonly metas _ _ _ _ _ _ _ _ _ _ h
  rw [hl,fold_append]
  change v ix infos (fold u s v w before initial) = _
  rw [boundary] at hi
  funext key
  exact frame _ _ _ _ _ hi key (readonly key)

/-- A present settlement plan appends its exact signed copy-two invocation;
only the plan's two writable token keys can change. -/
theorem settlement_fold_frame
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (before : PhysicalAccountState)
    (r after : processor.SolanaPoolCpiRuntimeV1)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (p : vault.LegacyWithdrawalTransferPlanV1)
    (writable : ∀ key, instructionWritable p.instruction key ↔ key = p.vault ∨ key = p.destination)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged solana) (r,[]) accounts master start (some (.Spl p)) =
      .ok (.Ok (),(after,calls))) :
    ∀ key, key ≠ p.vault → key ≠ p.destination →
      fold u s v w before (calls.map Entry.pool) key = before key := by
  obtain ⟨infos,bytes,a,b,hcall,hl⟩ := settlement_log solana r after [] calls accounts master start p h
  change processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
    r p.instruction (Array.to_slice infos) (terminalSettlementSeeds bytes p) 0#usize 2#usize = _ at hcall
  rw [solana_signed_copy_two execute boundary] at hcall
  obtain ⟨answer,hc,he⟩ := bind_ok_inv _ _ _ hcall
  have he := congrArg Prod.fst (Result.ok_injective he)
  simp only at he
  rw [he] at hc
  rw [hl]
  intro key hv hd
  change s p.instruction (Array.to_slice infos) (terminalSettlementSeeds bytes p) before key = _
  apply frame _ _ _ _ _ _ _ before hc key
  intro hw
  exact (writable key).mp hw |>.elim hv hd

#print axioms fold_append
#print axioms verifier_readonly_log
#print axioms verifierStage_readonly
#print axioms dispatchTrace_readonly
#print axioms hostVerify_readonly
#print axioms verifyTrace_readonly
#print axioms verifier_fold
#print axioms settlement_fold_frame
end AspisRefine.State.MarkerFold33
end
