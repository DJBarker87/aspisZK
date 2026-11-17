# P1-ACC Round 30 — full statements and scope

All new theorems are local emitted-source instrumentation/evaluation helpers, not model, whole source-to-model, or security theorems. None uses a new behavior contract, PlatformWord64, an axiom declaration, or a hidden whole-handler premise. Type/data arguments and source-evaluation equations are universally quantified. The explicit h in collect_projects is a generic projection-composition premise, discharged with the proved source simulations at its concrete uses. Every other h is the stated supplied source evaluation; successful claims explicitly require `.Ok`. The proposed row is a Prop-valued def, never a theorem premise of any source-log proof.

## collect_projects

`docs/research/future-version/lean/refine/AspisCombinedHost30.lean:13`. Generic projection law; h is the explicitly supplied stage projection, not an assumed handler result.

Full source statement (all hypotheses included):

```lean
theorem collect_projects {R A S E : Type} (f : Result (A × (S × List E)))
    (g : Result (A × S)) (record : E → Entry R) (log : List (Entry R))
    (h : Projects (fun x => (x.1,x.2.1)) f g) :
    Projects Prod.fst (collect f record log) g
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## verifierStage_simulation

`docs/research/future-version/lean/refine/AspisCombinedHost30.lean:30`. Concrete Solana verifier runtime instance, retaining returned instruction/accounts/data in writer state.

Full source statement (all hypotheses included):

```lean
theorem verifierStage_simulation {R : Type} (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v : Unit) (log : List (Entry R)) :
    Projects Prod.fst (verifierStage plan proof master checkpoint lane registry program checkpoints v log)
      (pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
        plan proof master checkpoint lane registry program checkpoints v)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## dispatchTrace_simulation

`docs/research/future-version/lean/refine/AspisCombinedHost30.lean:238`. Concrete dispatch planner followed by instrumented form-6 dispatch.

Full source statement (all hypotheses included):

```lean
theorem dispatchTrace_simulation {R : Type}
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
  (current_slot : Std.U64) (log : List (Entry R)) :
    Projects Prod.fst (dispatchTrace pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot log) (pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## hostVerify_simulation

`docs/research/future-version/lean/refine/AspisCombinedHost30.lean:256`. Evaluation proof for the concrete terminal host verify method, retaining exact result and Unit host state.

Full source statement (all hypotheses included):

```lean
theorem hostVerify_simulation {R : Type}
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
  (current_slot : Std.U64) (log : List (Entry R)) :
    Projects Prod.fst (hostVerify self pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot log) (pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify self pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## verifyTrace_simulation

`docs/research/future-version/lean/refine/AspisCombinedHost30.lean:275`. Evaluation proof for emitted terminal verification and post-verifier checks, both checkpoint branches.

Full source statement (all hypotheses included):

```lean
theorem verifyTrace_simulation {R : Type}
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (inputs : pair_forest.TerminalInputsV1)
  (layout : pair_forest.PairForestSpendLayoutV1) (current_slot : Std.U64)
  (host : Unit) (log : List (Entry R)) :
    Projects Prod.fst (verifyTrace program_id accounts inputs layout current_slot host log) (pair_forest.verify_terminal_v1 pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1 program_id accounts inputs layout current_slot host)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## write_returned

`docs/research/future-version/lean/refine/AspisCombinedLog30.lean:9`. Exact append for a returned direct write, including returned ProgramError; account/range/bytes retained, no invoke.

Full source statement (all hypotheses included):

```lean
theorem write_returned {R : Type} (account : solana_account_info.AccountInfo)
    (start stop : Usize) (bytes : Slice U8) (initial : List (Entry R))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : account_write.write_account_data_v1 account start stop bytes = .ok answer) :
    write account start stop bytes initial =
      .ok (answer,initial ++ [.WRITE account start stop bytes answer])
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## rootWrites_log

`docs/research/future-version/lean/refine/AspisCombinedLog30.lean:21`. Every successful root-page write yields only WRITE entries; source branch controls one or two writes.

Full source statement (all hypotheses included):

```lean
theorem rootWrites_log {R : Type} (page : solana_account_info.AccountInfo)
    (w : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
    (h : rootWrites page w initial = .ok (.Ok (),out)) :
    ∃ writes, out = initial ++ writes ∧ writes.all Entry.isWrite = true
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## terminalWrites_log

`docs/research/future-version/lean/refine/AspisCombinedLog30.lean:37`. Every successful checked account-write stage appends only direct WRITE entries.

Full source statement (all hypotheses included):

```lean
theorem terminalWrites_log {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : Array U8 208#usize)
    (created : Option Usize) (initial out : List (Entry R))
    (h : terminalWrites accounts layout lane verified marker created initial = .ok (.Ok (),out)) :
    ∃ writes, out = initial ++ writes ∧ writes.all Entry.isWrite = true
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## terminal_stages

`docs/research/future-version/lean/refine/AspisCombinedLog30.lean:60`. Source-evaluated phase equations retain intermediate R/log/host endpoints in exact order.

Full source statement (all hypotheses included):

```lean
theorem terminal_stages {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (hostOut : Unit) (out : List (Entry R))
    (h : terminalTrace inst program accounts data slot rent r () [] = .ok ((.Ok (),s,hostOut),out)) :
    ∃ inputs layout marker plan created r1 verified host1 master image l1 l2 l3,
      prepareTrace inst program accounts inputs rent r [] = .ok ((.Ok (layout,marker,plan,created),r1),l1) ∧
      verifyTrace program accounts inputs layout slot () l1 = .ok ((.Ok verified,host1),l2) ∧
      settleTrace inst r1 accounts master layout.token_start plan l2 = .ok ((.Ok (),s),l3) ∧
      terminalWrites accounts layout inputs.lane verified image created l3 = .ok (.Ok (),out)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## combined_log_exact

`docs/research/future-version/lean/refine/AspisCombinedLog30.lean:82`. Successful combined run decomposes into Pool preparation, exactly one verifier CPI, Pool settlement, and WRITE-only suffix; no assumption on physical execution.

Full source statement (all hypotheses included):

```lean
theorem combined_log_exact {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),out)) :
    ∃ (pre post : List (CallRecord R)), ∃ ix infos returnedProgram returnedBytes writes,
      account_write.invoke_for_return_data_v1 ix infos = .ok (.Ok (some (returnedProgram,returnedBytes))) ∧
      out = pre.map Entry.pool ++
        [.verifier (.invoke_for_return_data () () ix infos (.Ok (some (returnedProgram,returnedBytes))))] ++
        post.map Entry.pool ++ writes ∧
      writes.all Entry.isWrite = true
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## verifier_log_exact

`docs/research/future-version/lean/refine/AspisCombinedOrder30.lean:9`. Successful generic verifier dispatch reaches one actual form-6 invocation and its final log is exactly initial plus that record.

Full source statement (all hypotheses included):

```lean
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
      out = initial ++ [.invoke_for_return_data v after ix infos (.Ok (some (returnedProgram,returnedBytes)))]
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## collect_inv

`docs/research/future-version/lean/refine/AspisCombinedOrder30.lean:86`. Inverts a returned collected stage into its source equation and exact append equation.

Full source statement (all hypotheses included):

```lean
theorem collect_inv {R A S E : Type} (f : Result (A × (S × List E)))
    (record : E → Entry R) (initial out : List (Entry R)) (a : A) (st : S)
    (h : collect f record initial = .ok ((a,st),out)) :
    ∃ calls, f = .ok (a,(st,calls)) ∧ out = initial ++ calls.map record
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## verifierStage_log

`docs/research/future-version/lean/refine/AspisCombinedOrder30.lean:102`. Successful concrete verifier stage appends exactly one verifier record and retains the opaque boundary return equation.

Full source statement (all hypotheses included):

```lean
theorem verifierStage_log {R : Type} (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v v' : Unit)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (initial out : List (Entry R))
    (h : verifierStage plan proof master checkpoint lane registry program checkpoints v initial =
      .ok ((.Ok answer,v'),out)) : VerifierSuffix initial out
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## dispatchTrace_log

`docs/research/future-version/lean/refine/AspisCombinedOrder30.lean:135`. Propagates that exact singleton suffix through successful dispatch planning.

Full source statement (all hypotheses included):

```lean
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
    (h : dispatchTrace pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot initial = .ok (.Ok answer,out)) : VerifierSuffix initial out
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## hostVerify_log

`docs/research/future-version/lean/refine/AspisCombinedOrder30.lean:158`. Propagates that exact singleton suffix through the concrete terminal host.

Full source statement (all hypotheses included):

```lean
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
    (h : hostVerify self pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot initial = .ok ((.Ok answer,hostOut),out)) : VerifierSuffix initial out
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## verifyTrace_log

`docs/research/future-version/lean/refine/AspisCombinedOrder30.lean:182`. Propagates the actual returned form-6 record through terminal verification; no metadata/byte behavior contract.

Full source statement (all hypotheses included):

```lean
theorem verifyTrace_log {R : Type}
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (inputs : pair_forest.TerminalInputsV1)
  (layout : pair_forest.PairForestSpendLayoutV1) (current_slot : Std.U64)
  (host : Unit)
    (answer : pair_forest.TerminalVerifiedV1) (hostOut : Unit) (initial out : List (Entry R))
    (h : verifyTrace program_id accounts inputs layout current_slot host initial = .ok ((.Ok answer,hostOut),out)) : VerifierSuffix initial out
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## verifier_primitive_simulation

`docs/research/future-version/lean/refine/AspisCombinedRuntime30.lean:46`. Local instrumentation law: exact generic form-6 method projection; arbitrary verifier instance and initial state/log, no behavior contract.

Full source statement (all hypotheses included):

```lean
theorem verifier_primitive_simulation {V : Type} (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (v : V) (log : List (VerifierRecord V)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) :
    Projects eraseVerifier ((loggedVerifier inst).invoke_for_return_data_v1 (v,log) ix infos)
      (inst.invoke_for_return_data_v1 v ix infos)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## verifier_simulation

`docs/research/future-version/lean/refine/AspisCombinedRuntime30.lean:65`. Local emitted generic verifier-dispatch simulation; all source control flow, arithmetic and rejection/abort behavior preserved; no source-to-model theorem.

Full source statement (all hypotheses included):

```lean
theorem verifier_simulation
  {R : Type _} (PairForestVerifierRuntimeV1Inst :
  pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
  (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
  (proof : solana_account_info.AccountInfo)
  (master : solana_account_info.AccountInfo)
  (checkpoint : solana_account_info.AccountInfo)
  (lane : solana_account_info.AccountInfo)
  (registry_accounts : Slice solana_account_info.AccountInfo)
  (verifier_program : solana_account_info.AccountInfo)
  (verifier_checkpoint : Slice solana_account_info.AccountInfo) (runtime : R) (log : List (VerifierRecord R)) :
    Projects eraseVerifier
      (pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier PairForestVerifierRuntimeV1Inst)
        plan proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint (runtime,log))
      (pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 PairForestVerifierRuntimeV1Inst
        plan proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## terminalTrace_simulation

`docs/research/future-version/lean/refine/AspisCombinedTerminal30.lean:84`. Whole with-host handler projection against the concrete emitted Solana host; retains result, R and host state.

Full source statement (all hypotheses included):

```lean
theorem terminalTrace_simulation
  {R : Type _}  (processorPoolCpiRuntimeV1Inst :
  processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) (current_slot : Std.U64)
  (rent : solana_rent.Rent) (runtime : R) (host : Unit) (log : List (Entry R)) :
    Projects Prod.fst (terminalTrace processorPoolCpiRuntimeV1Inst program_id accounts instruction_data current_slot rent runtime host log)
      (pair_forest.process_pair_forest_terminal_with_host_v1 processorPoolCpiRuntimeV1Inst
        pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        program_id accounts instruction_data current_slot rent runtime host)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## run_simulation

`docs/research/future-version/lean/refine/AspisCombinedTerminal30.lean:110`. Exact public handler projection for arbitrary inputs, runtime instance/state, and initial log; includes rejected and outer failure/divergence cases.

Full source statement (all hypotheses included):

```lean
theorem run_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r : R) (log : List (Entry R)) :
    Projects Prod.fst (run inst program accounts data slot rent r log)
      (pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## successful_run_logged

`docs/research/future-version/lean/refine/AspisCombinedTerminal30.lean:119`. Every supplied successful original evaluation has a returned combined run with the same result/final R.

Full source statement (all hypotheses included):

```lean
theorem successful_run_logged {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (h : pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r = .ok (.Ok (),s)) :
    ∃ log, run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## plain_projects

`docs/research/future-version/lean/refine/AspisCombinedWrites30.lean:115`. Generic monadic projection for an unchanged source operation.

Full source statement (all hypotheses included):

```lean
theorem plain_projects {R A : Type} (x : Result A) (log : List (Entry R)) :
    Projects Prod.fst (plain x log) x
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## emit_projects

`docs/research/future-version/lean/refine/AspisCombinedWrites30.lean:119`. Generic monadic projection for a returned operation with an appended observation.

Full source statement (all hypotheses included):

```lean
theorem emit_projects {R A : Type} (x : Result A) (record : A → Entry R) (log : List (Entry R)) :
    Projects Prod.fst (emit x record log) x
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## rootWrites_simulation

`docs/research/future-version/lean/refine/AspisCombinedWrites30.lean:136`. Local simulation for every root-page-write mode, including both AppendOne writes.

Full source statement (all hypotheses included):

```lean
theorem rootWrites_simulation {R : Type} (page : solana_account_info.AccountInfo)
    (w : pair_forest.RootPageWriteV1) (log : List (Entry R)) :
    Projects Prod.fst (rootWrites page w log) (pair_forest.write_root_page_v1 page w)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## terminalWrites_simulation

`docs/research/future-version/lean/refine/AspisCombinedWrites30.lean:142`. Local simulation for the complete checked direct-write stage.

Full source statement (all hypotheses included):

```lean
theorem terminalWrites_simulation {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : Array U8 208#usize)
    (created : Option Usize) (log : List (Entry R)) :
    Projects Prod.fst (terminalWrites accounts layout lane verified marker created log)
      (pair_forest.write_terminal_accounts_v1 accounts layout lane verified marker created)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## invokeBody_children

`docs/research/future-version/lean/refine/contracts/RuntimeCpi_children30.lean:32`. Synthetic frame-tree immediate-child computation only; supplied frames are data, not asserted valid.

Full source statement (all hypotheses included):

```lean
theorem invokeBody_children {R : Type} (empty : PhysicalAccountState)
    (frames : InvokeRecord R → FrameData) (calls : List (InvokeRecord R)) :
    directCalls22 (invokeBody empty frames calls) = calls.map (frameInvoke frames)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## combined_children_satisfier

`docs/research/future-version/lean/refine/contracts/RuntimeCpi_children30.lean:61`. A synthetic source-log framed tree satisfies the proposed row; no validator validity or effects asserted.

Full source statement (all hypotheses included):

```lean
theorem combined_children_satisfier {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (answer : core.result.Result Unit solana_program_error.ProgramError) (log : List (Entry R))
    (frames : InvokeRecord R → FrameData) (empty : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (h : run inst program accounts data slot rent r [] = .ok ((answer,s),log)) :
    AspisContracts.RuntimeCpi.children28Combined30 inst program accounts data slot rent r frames
      (.call ix accounts signers empty empty true (invokeBody empty frames (invokes log)))
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## successful_invokes_nonempty

`docs/research/future-version/lean/refine/contracts/RuntimeCpi_children30.lean:78`. Every successful combined run has an invoke, including private transfers (the verifier record).

Full source statement (all hypotheses included):

```lean
theorem successful_invokes_nonempty {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) : invokes log ≠ []
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## successful_erased_violator

`docs/research/future-version/lean/refine/contracts/RuntimeCpi_children30.lean:91`. Every successful combined run excludes the round-24 erasedRoot under the proposed row; does not adopt the row or establish deployment fidelity.

Full source statement (all hypotheses included):

```lean
theorem successful_erased_violator {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
    (frames : InvokeRecord R → FrameData) (empty : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
    ¬ AspisContracts.RuntimeCpi.children28Combined30 inst program accounts data slot rent r frames
      (erasedRoot24 ix accounts signers empty)
```

No physical post-state, child correspondence, persistence, bound or native-history claim follows.

## Fully qualified final X20 audit

Receipt: P1-ACC-r30-audit-2; 29 theorems and the proposed row. Full elaborated statements and exact axiom sets:

```text
@AspisRefine.Pool.Combined30.collect_projects : ∀ {R A S E : Type} (f : Aeneas.Std.Result (A × S × List E))
  (g : Aeneas.Std.Result (A × S)) (record : E → AspisRefine.Pool.Combined30.Entry R)
  (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Logged28.Projects (fun x => (x.1, x.2.1)) f g →
    AspisRefine.Pool.Logged28.Projects Prod.fst (AspisRefine.Pool.Combined30.collect f record log) g
'AspisRefine.Pool.Combined30.collect_projects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Combined30.verifierStage_simulation : ∀ {R : Type}
  (plan : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1)
  (proof master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (registry : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (program : AspisX2.solana_account_info.AccountInfo)
  (checkpoints : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (v : Unit)
  (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Logged28.Projects Prod.fst
    (AspisRefine.Pool.Combined30.verifierStage plan proof master checkpoint lane registry program checkpoints v log)
    (AspisX2.pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      AspisX2.pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      plan proof master checkpoint lane registry program checkpoints v)
'AspisRefine.Pool.Combined30.verifierStage_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.Pool.Combined30.dispatchTrace_simulation : ∀ {R : Type} (pool_program : solana_pubkey.Pubkey)
  (master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (policy : AspisX2.aspis_statement.pool_v1.format.VerifierPolicyV1)
  (registry_accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (verifier_program proof : AspisX2.solana_account_info.AccountInfo)
  (verifier_checkpoint : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (request : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (current_slot : Aeneas.Std.U64) (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Logged28.Projects Prod.fst
    (AspisRefine.Pool.Combined30.dispatchTrace pool_program master checkpoint lane policy registry_accounts
      verifier_program proof verifier_checkpoint request current_slot log)
    (AspisX2.pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 pool_program master checkpoint lane policy
      registry_accounts verifier_program proof verifier_checkpoint request current_slot)
'AspisRefine.Pool.Combined30.dispatchTrace_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.Pool.Combined30.hostVerify_simulation : ∀ {R : Type}
  (self : AspisX2.pair_forest.SolanaPairForestTerminalHostV1) (pool_program : solana_pubkey.Pubkey)
  (master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (policy : AspisX2.aspis_statement.pool_v1.format.VerifierPolicyV1)
  (registry_accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (verifier_program proof : AspisX2.solana_account_info.AccountInfo)
  (verifier_checkpoint : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (request : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (current_slot : Aeneas.Std.U64) (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Logged28.Projects Prod.fst
    (AspisRefine.Pool.Combined30.hostVerify self pool_program master checkpoint lane policy registry_accounts
      verifier_program proof verifier_checkpoint request current_slot log)
    (AspisX2.pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify self
      pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request
      current_slot)
'AspisRefine.Pool.Combined30.hostVerify_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.Pool.Combined30.verifyTrace_simulation : ∀ {R : Type} (program_id : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (current_slot : Aeneas.Std.U64) (host : Unit)
  (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Logged28.Projects Prod.fst
    (AspisRefine.Pool.Combined30.verifyTrace program_id accounts inputs layout current_slot host log)
    (AspisX2.pair_forest.verify_terminal_v1
      AspisX2.pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1 program_id
      accounts inputs layout current_slot host)
'AspisRefine.Pool.Combined30.verifyTrace_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Combined30.write_returned : ∀ {R : Type} (account : AspisX2.solana_account_info.AccountInfo)
  (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (initial : List (AspisRefine.Pool.Combined30.Entry R))
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisX2.account_write.write_account_data_v1 account start stop bytes = Aeneas.Std.Result.ok answer →
    AspisRefine.Pool.Combined30.write account start stop bytes initial =
      Aeneas.Std.Result.ok
        (answer, initial ++ [AspisRefine.Pool.Combined30.Entry.WRITE account start stop bytes answer])
'AspisRefine.Pool.Combined30.write_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Combined30.rootWrites_log : ∀ {R : Type} (page : AspisX2.solana_account_info.AccountInfo)
  (w : AspisX2.pair_forest.RootPageWriteV1) (initial out : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Combined30.rootWrites page w initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out) →
    ∃ writes, out = initial ++ writes ∧ writes.all AspisRefine.Pool.Combined30.Entry.isWrite = Bool.true
'AspisRefine.Pool.Combined30.rootWrites_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Combined30.terminalWrites_log : ∀ {R : Type}
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (verified : AspisX2.pair_forest.TerminalVerifiedV1) (marker : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (created : Option Aeneas.Std.Usize) (initial out : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Combined30.terminalWrites accounts layout lane verified marker created initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out) →
    ∃ writes, out = initial ++ writes ∧ writes.all AspisRefine.Pool.Combined30.Entry.isWrite = Bool.true
'AspisRefine.Pool.Combined30.terminalWrites_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.Pool.Combined30.terminal_stages : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (hostOut : Unit) (out : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Combined30.terminalTrace inst program accounts data slot rent r () [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s, hostOut), out) →
    ∃ inputs layout marker plan created r1 verified host1 master image l1 l2 l3,
      AspisRefine.Pool.Combined30.prepareTrace inst program accounts inputs rent r [] =
          Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), r1), l1) ∧
        AspisRefine.Pool.Combined30.verifyTrace program accounts inputs layout slot () l1 =
            Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok verified, host1), l2) ∧
          AspisRefine.Pool.Combined30.settleTrace inst r1 accounts master layout.token_start plan l2 =
              Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), l3) ∧
            AspisRefine.Pool.Combined30.terminalWrites accounts layout inputs.lane verified image created l3 =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)
'AspisRefine.Pool.Combined30.terminal_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Combined30.combined_log_exact : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (out : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Combined30.run inst program accounts data slot rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), out) →
    ∃ pre post ix infos returnedProgram returnedBytes writes,
      AspisX2.account_write.invoke_for_return_data_v1 ix infos =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some (returnedProgram, returnedBytes))) ∧
        out =
            List.map AspisRefine.Pool.Combined30.Entry.pool pre ++
                  [AspisRefine.Pool.Combined30.Entry.verifier
                      (AspisRefine.Pool.Combined30.VerifierRecord.invoke_for_return_data () () ix infos
                        (Aeneas.Std.core.result.Result.Ok (Option.some (returnedProgram, returnedBytes))))] ++
                List.map AspisRefine.Pool.Combined30.Entry.pool post ++
              writes ∧
          writes.all AspisRefine.Pool.Combined30.Entry.isWrite = Bool.true
'AspisRefine.Pool.Combined30.combined_log_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Combined30.verifier_log_exact : ∀ {V : Type}
  (inst : AspisX2.pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
  (plan : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1)
  (proof master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (registry : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (program : AspisX2.solana_account_info.AccountInfo)
  (checkpoints : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (v after : V)
  (initial out : List (AspisRefine.Pool.Combined30.VerifierRecord V))
  (answer : AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1),
  AspisX2.pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        (AspisRefine.Pool.Combined30.loggedVerifier inst) plan proof master checkpoint lane registry program checkpoints
        (v, initial) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok answer, after, out) →
    ∃ ix infos returnedProgram returnedBytes,
      inst.invoke_for_return_data_v1 v ix infos =
          Aeneas.Std.Result.ok
            (Aeneas.Std.core.result.Result.Ok (Option.some (returnedProgram, returnedBytes)), after) ∧
        out =
          initial ++
            [AspisRefine.Pool.Combined30.VerifierRecord.invoke_for_return_data v after ix infos
                (Aeneas.Std.core.result.Result.Ok (Option.some (returnedProgram, returnedBytes)))]
'AspisRefine.Pool.Combined30.verifier_log_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.Pool.Combined30.collect_inv : ∀ {R A S E : Type} (f : Aeneas.Std.Result (A × S × List E))
  (record : E → AspisRefine.Pool.Combined30.Entry R) (initial out : List (AspisRefine.Pool.Combined30.Entry R)) (a : A)
  (st : S),
  AspisRefine.Pool.Combined30.collect f record initial = Aeneas.Std.Result.ok ((a, st), out) →
    ∃ calls, f = Aeneas.Std.Result.ok (a, st, calls) ∧ out = initial ++ List.map record calls
'AspisRefine.Pool.Combined30.collect_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Combined30.verifierStage_log : ∀ {R : Type}
  (plan : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1)
  (proof master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (registry : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (program : AspisX2.solana_account_info.AccountInfo)
  (checkpoints : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (v v' : Unit)
  (answer : AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Combined30.verifierStage plan proof master checkpoint lane registry program checkpoints v initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok answer, v'), out) →
    AspisRefine.Pool.Combined30.VerifierSuffix initial out
'AspisRefine.Pool.Combined30.verifierStage_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.Pool.Combined30.dispatchTrace_log : ∀ {R : Type} (pool_program : solana_pubkey.Pubkey)
  (master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (policy : AspisX2.aspis_statement.pool_v1.format.VerifierPolicyV1)
  (registry_accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (verifier_program proof : AspisX2.solana_account_info.AccountInfo)
  (verifier_checkpoint : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (request : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (current_slot : Aeneas.Std.U64) (answer : AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Combined30.dispatchTrace pool_program master checkpoint lane policy registry_accounts
        verifier_program proof verifier_checkpoint request current_slot initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok answer, out) →
    AspisRefine.Pool.Combined30.VerifierSuffix initial out
'AspisRefine.Pool.Combined30.dispatchTrace_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.Pool.Combined30.hostVerify_log : ∀ {R : Type} (self : AspisX2.pair_forest.SolanaPairForestTerminalHostV1)
  (pool_program : solana_pubkey.Pubkey) (master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (policy : AspisX2.aspis_statement.pool_v1.format.VerifierPolicyV1)
  (registry_accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (verifier_program proof : AspisX2.solana_account_info.AccountInfo)
  (verifier_checkpoint : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (request : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (current_slot : Aeneas.Std.U64) (answer : AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1)
  (hostOut : Unit) (initial out : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Combined30.hostVerify self pool_program master checkpoint lane policy registry_accounts
        verifier_program proof verifier_checkpoint request current_slot initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok answer, hostOut), out) →
    AspisRefine.Pool.Combined30.VerifierSuffix initial out
'AspisRefine.Pool.Combined30.hostVerify_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.Pool.Combined30.verifyTrace_log : ∀ {R : Type} (program_id : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (current_slot : Aeneas.Std.U64) (host : Unit)
  (answer : AspisX2.pair_forest.TerminalVerifiedV1) (hostOut : Unit)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Combined30.verifyTrace program_id accounts inputs layout current_slot host initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok answer, hostOut), out) →
    AspisRefine.Pool.Combined30.VerifierSuffix initial out
'AspisRefine.Pool.Combined30.verifyTrace_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Combined30.verifier_primitive_simulation : ∀ {V : Type}
  (inst : AspisX2.pair_forest_dispatch.PairForestVerifierRuntimeV1 V) (v : V)
  (log : List (AspisRefine.Pool.Combined30.VerifierRecord V)) (ix : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.Pool.Logged28.Projects AspisRefine.Pool.Combined30.eraseVerifier
    ((AspisRefine.Pool.Combined30.loggedVerifier inst).invoke_for_return_data_v1 (v, log) ix infos)
    (inst.invoke_for_return_data_v1 v ix infos)
'AspisRefine.Pool.Combined30.verifier_primitive_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Combined30.verifier_simulation : ∀ {R : Type}
  (PairForestVerifierRuntimeV1Inst : AspisX2.pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
  (plan : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1)
  (proof master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (registry_accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (verifier_program : AspisX2.solana_account_info.AccountInfo)
  (verifier_checkpoint : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (runtime : R)
  (log : List (AspisRefine.Pool.Combined30.VerifierRecord R)),
  AspisRefine.Pool.Logged28.Projects AspisRefine.Pool.Combined30.eraseVerifier
    (AspisX2.pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      (AspisRefine.Pool.Combined30.loggedVerifier PairForestVerifierRuntimeV1Inst) plan proof master checkpoint lane
      registry_accounts verifier_program verifier_checkpoint (runtime, log))
    (AspisX2.pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 PairForestVerifierRuntimeV1Inst plan proof
      master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime)
'AspisRefine.Pool.Combined30.verifier_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.Pool.Combined30.terminalTrace_simulation : ∀ {R : Type}
  (processorPoolCpiRuntimeV1Inst : AspisX2.processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (instruction_data : Aeneas.Std.Slice Aeneas.Std.U8) (current_slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (runtime : R) (host : Unit) (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Logged28.Projects Prod.fst
    (AspisRefine.Pool.Combined30.terminalTrace processorPoolCpiRuntimeV1Inst program_id accounts instruction_data
      current_slot rent runtime host log)
    (AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1 processorPoolCpiRuntimeV1Inst
      AspisX2.pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1 program_id
      accounts instruction_data current_slot rent runtime host)
'AspisRefine.Pool.Combined30.terminalTrace_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Combined30.run_simulation : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r : R)
  (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Logged28.Projects Prod.fst
    (AspisRefine.Pool.Combined30.run inst program accounts data slot rent r log)
    (AspisX2.pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r)
'AspisRefine.Pool.Combined30.run_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Combined30.successful_run_logged : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R),
  AspisX2.pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), s) →
    ∃ log,
      AspisRefine.Pool.Combined30.run inst program accounts data slot rent r [] =
        Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), log)
'AspisRefine.Pool.Combined30.successful_run_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Combined30.plain_projects : ∀ {R A : Type} (x : Aeneas.Std.Result A)
  (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Logged28.Projects Prod.fst (AspisRefine.Pool.Combined30.plain x log) x
'AspisRefine.Pool.Combined30.plain_projects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Combined30.emit_projects : ∀ {R A : Type} (x : Aeneas.Std.Result A)
  (record : A → AspisRefine.Pool.Combined30.Entry R) (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Logged28.Projects Prod.fst (AspisRefine.Pool.Combined30.emit x record log) x
'AspisRefine.Pool.Combined30.emit_projects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Combined30.rootWrites_simulation : ∀ {R : Type} (page : AspisX2.solana_account_info.AccountInfo)
  (w : AspisX2.pair_forest.RootPageWriteV1) (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Logged28.Projects Prod.fst (AspisRefine.Pool.Combined30.rootWrites page w log)
    (AspisX2.pair_forest.write_root_page_v1 page w)
'AspisRefine.Pool.Combined30.rootWrites_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Combined30.terminalWrites_simulation : ∀ {R : Type}
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (verified : AspisX2.pair_forest.TerminalVerifiedV1) (marker : Aeneas.Std.Array Aeneas.Std.U8 208#usize)
  (created : Option Aeneas.Std.Usize) (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Logged28.Projects Prod.fst
    (AspisRefine.Pool.Combined30.terminalWrites accounts layout lane verified marker created log)
    (AspisX2.pair_forest.write_terminal_accounts_v1 accounts layout lane verified marker created)
'AspisRefine.Pool.Combined30.terminalWrites_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.Pool.Combined30.invokeBody_children : ∀ {R : Type} (empty : AspisX2.PhysicalAccountState)
  (frames : AspisRefine.Pool.Combined30.InvokeRecord R → AspisRefine.Pool.Logged28.FrameData)
  (calls : List (AspisRefine.Pool.Combined30.InvokeRecord R)),
  AspisRefine.Payment.directCalls22 (AspisRefine.Pool.Combined30.invokeBody empty frames calls) =
    List.map (AspisRefine.Pool.Combined30.frameInvoke frames) calls
'AspisRefine.Pool.Combined30.invokeBody_children' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Combined30.combined_children_satisfier : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (log : List (AspisRefine.Pool.Combined30.Entry R))
  (frames : AspisRefine.Pool.Combined30.InvokeRecord R → AspisRefine.Pool.Logged28.FrameData)
  (empty : AspisX2.PhysicalAccountState) (ix : AspisX2.solana_instruction.Instruction)
  (signers : List solana_pubkey.Pubkey),
  AspisRefine.Pool.Combined30.run inst program accounts data slot rent r [] = Aeneas.Std.Result.ok ((answer, s), log) →
    AspisContracts.RuntimeCpi.children28Combined30 inst program accounts data slot rent r frames
      (AspisRefine.Payment.Execution21.call ix accounts signers empty empty Bool.true
        (AspisRefine.Pool.Combined30.invokeBody empty frames (AspisRefine.Pool.Combined30.invokes log)))
'AspisRefine.Pool.Combined30.combined_children_satisfier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Combined30.successful_invokes_nonempty : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (log : List (AspisRefine.Pool.Combined30.Entry R)),
  AspisRefine.Pool.Combined30.run inst program accounts data slot rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), log) →
    AspisRefine.Pool.Combined30.invokes log ≠ []
'AspisRefine.Pool.Combined30.successful_invokes_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Combined30.successful_erased_violator : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (log : List (AspisRefine.Pool.Combined30.Entry R))
  (frames : AspisRefine.Pool.Combined30.InvokeRecord R → AspisRefine.Pool.Logged28.FrameData)
  (empty : AspisX2.PhysicalAccountState) (ix : AspisX2.solana_instruction.Instruction)
  (signers : List solana_pubkey.Pubkey),
  AspisRefine.Pool.Combined30.run inst program accounts data slot rent r [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), s), log) →
    ¬AspisContracts.RuntimeCpi.children28Combined30 inst program accounts data slot rent r frames
        (AspisRefine.Payment.erasedRoot24 ix accounts signers empty)
'AspisRefine.Pool.Combined30.successful_erased_violator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisContracts.RuntimeCpi.children28Combined30 : {R : Type} →
  AspisX2.processor.PoolCpiRuntimeV1 R →
    solana_pubkey.Pubkey →
      Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo →
        Aeneas.Std.Slice Aeneas.Std.U8 →
          Aeneas.Std.U64 →
            AspisX2.solana_rent.Rent →
              R →
                (AspisRefine.Pool.Combined30.InvokeRecord R → AspisRefine.Pool.Logged28.FrameData) →
                  AspisRefine.Payment.Execution21 → Prop
'AspisContracts.RuntimeCpi.children28Combined30' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
```
