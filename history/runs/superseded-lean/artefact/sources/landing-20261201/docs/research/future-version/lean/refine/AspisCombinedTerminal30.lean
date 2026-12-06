import AspisCombinedHost30

namespace AspisRefine.Pool.Combined30
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result Logged28
noncomputable section

macro "terminal_project" : tactic => `(tactic|
  repeat' ((try dsimp only [StateT.instMonad, Bind.bind, StateT.run, StateT.bind, StateT.pure,
      MonadLift.monadLift, liftM, MonadLiftT.monadLift, Aeneas.Std.uncurry, id_eq, write]); first
    | exact plain_projects _ _
    | exact emit_projects _ _ _
    | exact projects_refl _
    | apply projects_return
    | (guard_project_bind; apply projects_bind (erase := id))
    | (guard_project_bind; apply projects_bind (erase := Prod.fst))
    | (rintro ⟨value,log⟩)
    | intro value
    | (casesm _ × _)
    | split))


def prepareTrace {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (r : R) :=
  collect (pair_forest.prepare_terminal_marker_v1 (logged inst) program accounts inputs rent (r,[])) Entry.pool

def settleTrace {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (plan : Option vault.LegacyWithdrawalTransferPlanV1) :=
  collect (pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r,[]) accounts master start plan) Entry.pool

def feeTrace {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool) (plan : vault.LegacyWithdrawalTransferPlanV1) :=
  collect (pair_forest.settle_terminal_fee_v1 (logged inst) (r,[]) accounts master start withdrawal plan)
    Entry.pool

def terminalTrace
  {R : Type _}  (processorPoolCpiRuntimeV1Inst :
  processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) (current_slot : Std.U64)
  (rent : solana_rent.Rent) (runtime : R) (host : Unit) :
  Trace R ((core.result.Result Unit solana_program_error.ProgramError) × R ×
    Unit)
  := do
  let r ←
    pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data
  match r with
  | core.result.Result.Ok inputs =>
    let (r1, runtime1) ←
      prepareTrace processorPoolCpiRuntimeV1Inst
        program_id accounts inputs rent runtime
    match r1 with
    | core.result.Result.Ok prepared =>
      let (layout, ready_marker, withdrawal_plan, fee_plan, created_marker_data_len) :=
        prepared
      let (r2, host1) ←
        verifyTrace program_id
          accounts inputs layout current_slot host
      match r2 with
      | core.result.Result.Ok verified =>
        let ai ← Slice.index_usize accounts 0#usize
        let (r3, runtime2) ←
          settleTrace
            processorPoolCpiRuntimeV1Inst runtime1 accounts ai
            layout.token_start withdrawal_plan
        match r3 with
        | core.result.Result.Ok _ =>
          match fee_plan with
          | none =>
            let a ←
              nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker
                ready_marker
            let r4 ←
              terminalWrites accounts layout inputs.lane
                verified a created_marker_data_len
            match r4 with
            | core.result.Result.Ok _ =>
              let s ← lift (Array.to_slice verified.result_bytes)
              let host2 ← pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data host1 s
              ok (core.result.Result.Ok (), runtime2, host2)
            | core.result.Result.Err _ => ok (r4, runtime2, host1)
          | some plan =>
            let (r4, runtime3) ←
              feeTrace processorPoolCpiRuntimeV1Inst runtime2 accounts ai
                layout.token_start inputs.withdrawal plan
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let a ←
                nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker
                  ready_marker
              let r5 ←
                terminalWrites accounts layout inputs.lane
                  verified a created_marker_data_len
              match r5 with
              | core.result.Result.Ok _ =>
                let s ← lift (Array.to_slice verified.result_bytes)
                let host2 ← pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data host1 s
                ok (core.result.Result.Ok (), runtime3, host2)
              | core.result.Result.Err _ => ok (r5, runtime3, host1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame
                  solana_program_error.ProgramError) residual
              ok (r5, runtime3, host1)
        | core.result.Result.Err _ => ok (r3, runtime2, host1)
      | core.result.Result.Err err =>
        ok (core.result.Result.Err err, runtime1, host1)
    | core.result.Result.Err err =>
      ok (core.result.Result.Err err, runtime1, host)
  | core.result.Result.Err err =>
    ok (core.result.Result.Err err, runtime, host)

theorem terminalTrace_simulation
  {R : Type _}  (processorPoolCpiRuntimeV1Inst :
  processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) (current_slot : Std.U64)
  (rent : solana_rent.Rent) (runtime : R) (host : Unit) (log : List (Entry R)) :
    Projects Prod.fst (terminalTrace processorPoolCpiRuntimeV1Inst program_id accounts instruction_data current_slot rent runtime host log)
      (pair_forest.process_pair_forest_terminal_with_host_v1 processorPoolCpiRuntimeV1Inst
        pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        program_id accounts instruction_data current_slot rent runtime host) := by
  unfold terminalTrace pair_forest.process_pair_forest_terminal_with_host_v1
  terminal_project
  all_goals first
  | exact verifyTrace_simulation _ _ _ _ _ _ _
  | exact terminalWrites_simulation _ _ _ _ _ _ _
  | (apply collect_projects; exact prepare_simulation _ _ _ _ _ _ _)
  | (apply collect_projects; exact settle_simulation _ _ _ _ _ _ _)
  | (apply collect_projects; exact fee_settle_simulation _ _ _ _ _ _ _ _)

/-- Exact public-handler interface with a single combined returned log. -/
def run {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r : R) :
    Trace R (core.result.Result Unit solana_program_error.ProgramError × R) := do
  let (answer,s,_) ← terminalTrace inst program accounts data slot rent r ()
  pure (answer,s)

theorem run_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r : R) (log : List (Entry R)) :
    Projects Prod.fst (run inst program accounts data slot rent r log)
      (pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r) := by
  unfold run pair_forest.process_pair_forest_terminal_v1
  terminal_project
  all_goals exact terminalTrace_simulation _ _ _ _ _ _ _ _ _

theorem successful_run_logged {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (h : pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r = .ok (.Ok (),s)) :
    ∃ log, run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log) := by
  have hp := run_simulation inst program accounts data slot rent r []
  unfold Projects at hp
  rw [h] at hp
  obtain ⟨⟨answer,log⟩,hc,he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  exact ⟨log, by simpa only [← ha] using hc⟩

#print axioms terminalTrace_simulation
#print axioms run_simulation
#print axioms successful_run_logged
end
end AspisRefine.Pool.Combined30
