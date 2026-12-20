import E2EPortHNightPrepareOccurrence
import E2EPortH1Chain

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisRefine
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.MemoizedProgramLaw

private abbrev Prepared :=
  core.result.Result (pair_forest.PairForestSpendLayoutV1 ×
    nullifier.PlannedPairForestNullifierMarkerV1 × Option pair_forest.TerminalWithdrawalPlanV1 ×
    Option pair_forest.TerminalWithdrawalPlanV1 × Option Usize)
    solana_program_error.ProgramError

private abbrev TerminalOutcome (R : Type) :=
  core.result.Result Unit solana_program_error.ProgramError × R × Unit

private def afterPreparation {R : Type} (sp : TerminalSpec) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (slot : U64) (host : Unit)
    (r1 : Prepared) (runtime1 : R) : Trace32 R (TerminalOutcome R) := do
  match r1 with
  | core.result.Result.Ok prepared =>
    let (layout, ready_marker, withdrawal_plan, fee_plan, created_marker_data_len) := prepared
    let (r2, host1) ← verifyTrace32S sp program accounts inputs layout slot host
    match r2 with
    | core.result.Result.Ok verified =>
      let ai ← Slice.index_usize accounts 0#usize
      let (r3, runtime2) ←
        settleTrace32 inst runtime1 accounts ai
          layout.token_start withdrawal_plan
      match r3 with
      | core.result.Result.Ok _ =>
        match fee_plan with
        | none =>
          let a ← nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready_marker
          let r4 ←
            terminalWrites32 accounts layout inputs.lane verified a created_marker_data_len
          match r4 with
          | core.result.Result.Ok _ =>
            let s ← lift (Array.to_slice verified.result_bytes)
            let host2 ←
              sp.srd
                host1 s
            ok (core.result.Result.Ok (), runtime2, host2)
          | core.result.Result.Err _ => ok (r4, runtime2, host1)
        | some plan =>
          let (r4, runtime3) ←
            feeTrace32 inst runtime2 accounts ai
              layout.token_start inputs.withdrawal plan
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let a ←
              nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready_marker
            let r5 ←
              terminalWrites32 accounts layout inputs.lane verified a created_marker_data_len
            match r5 with
            | core.result.Result.Ok _ =>
              let s ← lift (Array.to_slice verified.result_bytes)
              let host2 ←
                sp.srd
                  host1 s
              ok (core.result.Result.Ok (), runtime3, host2)
            | core.result.Result.Err _ => ok (r5, runtime3, host1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame solana_program_error.ProgramError) residual
            ok (r5, runtime3, host1)
      | core.result.Result.Err _ => ok (r3, runtime2, host1)
    | core.result.Result.Err err => ok (core.result.Result.Err err, runtime1, host1)
  | core.result.Result.Err err => ok (core.result.Result.Err err, runtime1, host)

private theorem terminal_factor {R : Type} (sp : TerminalSpec) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : R) (host : Unit) :
    terminalTrace32S sp inst program accounts data slot rent runtime host =
      (do
        let loaded ← pair_forest.load_terminal_inputs_v1 program accounts data
        match loaded with
        | .Err err => ok (.Err err, runtime, host)
        | .Ok inputs =>
          let (prepared, after) ← prepareTrace32 inst program accounts inputs rent runtime
          afterPreparation sp inst program accounts inputs slot host prepared after) := by
  unfold terminalTrace32S
  congr 1
  funext loaded
  cases loaded with
  | Err err => rfl
  | Ok inputs =>
    dsimp only
    apply congrArg (Bind.bind (prepareTrace32 inst program accounts inputs rent runtime))
    funext occurrence
    rcases occurrence with ⟨prepared, after⟩
    cases prepared with
    | Err err => rfl
    | Ok values =>
      rcases values with ⟨layout, marker, withdrawal, fee, created⟩
      rfl

/-- Observe the direct Pool preparation reads during this terminal execution.
The original suffix receives the instrumented preparation's actual return
value and extended log. Other SHA sites still have their old interpretations. -/
def terminalTrace32Reads {R : Type} (sp : TerminalSpec) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : R) (host : Unit)
    (initial : List (Entry32 R)) : Trace (TerminalOutcome R × List (Entry32 R)) :=
  (Trace.lift (pair_forest.load_terminal_inputs_v1 program accounts data)).bind fun loaded =>
    match loaded with
    | .Err err => Trace.lift (.ok ((.Err err, runtime, host), initial))
    | .Ok inputs =>
      (prepareTrace32Reads inst program accounts inputs rent runtime initial).bind fun
        ((prepared, after), log) =>
          Trace.lift (afterPreparation sp inst program accounts inputs slot host prepared after log)

/-- Erasure preserves the entire terminal outcome and physical event log,
including the rejected and outer-failure paths. -/
theorem terminalTrace32Reads_outcome {R : Type} (sp : TerminalSpec) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : R) (host : Unit)
    (initial : List (Entry32 R)) :
    outcome sdkDigest (terminalTrace32Reads sp inst program accounts data slot rent runtime host initial) =
      terminalTrace32S sp inst program accounts data slot rent runtime host initial := by
  rw [terminal_factor, terminalTrace32Reads, outcome_bind, outcome_lift]
  simp only [Bind.bind, StateT.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
    plain32, Aeneas.Std.bind_assoc, bind_ok]
  apply congrArg (Aeneas.Std.bind (pair_forest.load_terminal_inputs_v1 program accounts data))
  funext loaded
  cases loaded with
  | Err err => simp only [outcome_lift, plain32, bind_ok]
  | Ok inputs =>
    rw [outcome_bind, prepareTrace32Reads_outcome]
    rfl

/-- The entire terminal's observation is empty if input loading stops, and
otherwise contains exactly the one reached preparation's reads. -/
theorem terminalTrace32Reads_log {R : Type} (digest : Parts → Result DigestBytes)
    (sp : TerminalSpec) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : R) (host : Unit)
    (initial : List (Entry32 R)) :
    (eval digest (terminalTrace32Reads sp inst program accounts data slot rent runtime host initial)).1 =
      (match (pair_forest.load_terminal_inputs_v1 program accounts data).match with
       | .ok (.Ok inputs) =>
         (eval digest (prepareTrace32Reads inst program accounts inputs rent runtime initial)).1
       | _ => []) := by
  unfold terminalTrace32Reads Trace.bind
  rw [AspisV8R19.OracleProgramOps.eval_bind]
  dsimp only [Trace.lift, eval, List.nil_append]
  rcases AspisE2E.PoolCostF.result_trichotomy
    (pair_forest.load_terminal_inputs_v1 program accounts data) with ⟨loaded, h⟩ | ⟨err, h⟩ | h
  · rw [h]
    cases loaded with
    | Err err => rfl
    | Ok inputs => exact reads_bind_lift _ _ _
  · rw [h]
    rfl
  · rw [h]
    rfl

theorem terminalTrace32Reads_count {R : Type} (digest : Parts → Result DigestBytes)
    (sp : TerminalSpec) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : R) (host : Unit)
    (initial : List (Entry32 R)) :
    (eval digest (terminalTrace32Reads sp inst program accounts data slot rent runtime host initial)).1.length ≤ 2 := by
  rw [terminalTrace32Reads_log]
  split
  · exact prepareTrace32Reads_count _ _ _ _ _ _ _ _
  · exact Nat.zero_le _

#print axioms terminalTrace32Reads_outcome
#print axioms terminalTrace32Reads_log
#print axioms terminalTrace32Reads_count

end AspisE2E.PortH.Night.Sha
