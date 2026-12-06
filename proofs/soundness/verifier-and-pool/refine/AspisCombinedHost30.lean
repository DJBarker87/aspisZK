import AspisCombinedWrites30

namespace AspisRefine.Pool.Combined30
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result Logged28
noncomputable section

/-- Collect a completed runtime stage at its source position, never reorder stages. -/
def collect {R A S E : Type} (f : Result (A × (S × List E)))
    (record : E → Entry R) : Trace R (A × S) := fun log => do
  let (a,s,calls) ← f
  ok ((a,s),log ++ calls.map record)

theorem collect_projects {R A S E : Type} (f : Result (A × (S × List E)))
    (g : Result (A × S)) (record : E → Entry R) (log : List (Entry R))
    (h : Projects (fun x => (x.1,x.2.1)) f g) :
    Projects Prod.fst (collect f record log) g := by
  unfold Projects at *
  rw [← h]
  simp only [collect, bind_tc_eq, Aeneas.Std.bind_assoc, Aeneas.Std.uncurry, bind_ok]

def verifierStage {R : Type} (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v : Unit) :
    Trace R (core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1 solana_program_error.ProgramError × Unit) :=
  collect (pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
    (loggedVerifier pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1)
    plan proof master checkpoint lane registry program checkpoints (v,[])) Entry.verifier

theorem verifierStage_simulation {R : Type} (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v : Unit) (log : List (Entry R)) :
    Projects Prod.fst (verifierStage plan proof master checkpoint lane registry program checkpoints v log)
      (pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
        plan proof master checkpoint lane registry program checkpoints v) := by
  apply collect_projects
  exact verifier_simulation _ _ _ _ _ _ _ _ _ _ []

def dispatchTrace {R : Type}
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
  (current_slot : Std.U64) :
  Trace R (core.result.Result
    pair_forest_dispatch.AuthenticatedPairForestResultV1
    solana_program_error.ProgramError)
  := do
  let r ←
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool_program
      master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, _) ←
      verifierStage
        val proof master checkpoint lane registry_accounts verifier_program
        verifier_checkpoint ()
    ok r1
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      pair_forest_dispatch.AuthenticatedPairForestResultV1
      (core.convert.FromSame solana_program_error.ProgramError) residual

def hostVerify {R : Type}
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
  (current_slot : Std.U64) :
  Trace R ((core.result.Result
    pair_forest_dispatch.AuthenticatedPairForestResultV1
    solana_program_error.ProgramError) ×
    pair_forest.SolanaPairForestTerminalHostV1)
  := do
  let r ←
    dispatchTrace pool_program
      master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot
  ok (r, self)

def verifyTrace {R : Type}
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (inputs : pair_forest.TerminalInputsV1)
  (layout : pair_forest.PairForestSpendLayoutV1) (current_slot : Std.U64)
  (host : Unit) :
  Trace R ((core.result.Result pair_forest.TerminalVerifiedV1
    solana_program_error.ProgramError) × Unit)
  := do
  let ai ← Slice.index_usize accounts 0#usize
  let ai1 ← Slice.index_usize accounts 1#usize
  let ai2 ← Slice.index_usize accounts 2#usize
  let i ← lift (Std.Usize.wrapping_add layout.registry_start 2#usize)
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      solana_account_info.AccountInfo) accounts
      { start := layout.registry_start, «end» := i }
  let ai3 ← Slice.index_usize accounts layout.verifier_index
  let ai4 ← Slice.index_usize accounts layout.proof_index
  match layout.verifier_checkpoint_index with
  | none =>
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice
        solana_account_info.AccountInfo) accounts { «end» := 0#usize }
    let (r, host1) ←
      hostVerify host program_id ai ai1 ai2
        inputs.master.verifier_policy s ai3 ai4 s1 inputs.request current_slot
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let result ←
        pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value val
      let r1 ←
        pair_forest.validate_authenticated_terminal_result_v1 ai.key 
          ai1.key ai2.key inputs.master inputs.checkpoint inputs.lane
          inputs.output_lane inputs.request result
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r2 ← pair_forest.next_lane_image_box_v1 inputs.lane result
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r3 ← pair_forest.terminal_result_bytes_box_v1 result
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            ok (core.result.Result.Ok
              {
                authenticated := val,
                next_lane_image := val1,
                result_bytes := val2
              }, host1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                pair_forest.TerminalVerifiedV1 (core.convert.FromSame
                solana_program_error.ProgramError) residual
            ok (r4, host1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              pair_forest.TerminalVerifiedV1 (core.convert.FromSame
              solana_program_error.ProgramError) residual
          ok (r3, host1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            pair_forest.TerminalVerifiedV1 (core.convert.FromSame
            solana_program_error.ProgramError) residual
        ok (r2, host1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          pair_forest.TerminalVerifiedV1 (core.convert.FromSame
          solana_program_error.ProgramError) residual
      ok (r1, host1)
  | some index =>
    let i1 ← lift (Std.Usize.wrapping_add index 1#usize)
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        solana_account_info.AccountInfo) accounts
        { start := index, «end» := i1 }
    let (r, host1) ←
      hostVerify host program_id ai ai1 ai2
        inputs.master.verifier_policy s ai3 ai4 s1 inputs.request current_slot
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let result ←
        pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value val
      let r1 ←
        pair_forest.validate_authenticated_terminal_result_v1 ai.key 
          ai1.key ai2.key inputs.master inputs.checkpoint inputs.lane
          inputs.output_lane inputs.request result
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r2 ← pair_forest.next_lane_image_box_v1 inputs.lane result
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r3 ← pair_forest.terminal_result_bytes_box_v1 result
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            ok (core.result.Result.Ok
              {
                authenticated := val,
                next_lane_image := val1,
                result_bytes := val2
              }, host1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                pair_forest.TerminalVerifiedV1 (core.convert.FromSame
                solana_program_error.ProgramError) residual
            ok (r4, host1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              pair_forest.TerminalVerifiedV1 (core.convert.FromSame
              solana_program_error.ProgramError) residual
          ok (r3, host1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            pair_forest.TerminalVerifiedV1 (core.convert.FromSame
            solana_program_error.ProgramError) residual
        ok (r2, host1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          pair_forest.TerminalVerifiedV1 (core.convert.FromSame
          solana_program_error.ProgramError) residual
      ok (r1, host1)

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
    Projects Prod.fst (dispatchTrace pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot log) (pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot) := by
  unfold dispatchTrace pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1
  trace_project
  all_goals first | exact verifierStage_simulation _ _ _ _ _ _ _ _ _ _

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
    Projects Prod.fst (hostVerify self pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot log) (pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify self pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot) := by
  unfold hostVerify pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify
  trace_project
  all_goals first | exact dispatchTrace_simulation _ _ _ _ _ _ _ _ _ _ _ _

theorem verifyTrace_simulation {R : Type}
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (inputs : pair_forest.TerminalInputsV1)
  (layout : pair_forest.PairForestSpendLayoutV1) (current_slot : Std.U64)
  (host : Unit) (log : List (Entry R)) :
    Projects Prod.fst (verifyTrace program_id accounts inputs layout current_slot host log) (pair_forest.verify_terminal_v1 pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1 program_id accounts inputs layout current_slot host) := by
  unfold verifyTrace pair_forest.verify_terminal_v1
  cases h : layout.verifier_checkpoint_index <;> simp only [h] <;> trace_project
  all_goals first | exact hostVerify_simulation _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms collect_projects
#print axioms verifierStage_simulation
#print axioms dispatchTrace_simulation
#print axioms hostVerify_simulation
#print axioms verifyTrace_simulation
end
end AspisRefine.Pool.Combined30
