import AspisStateHandlerLogs5

/-! Status: target not yet established. Computed source logs, not a physical endpoint assertion. -/
namespace AspisRefine.State.Log5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
noncomputable section
open Aeneas.Std.Result

def dispatchTrace5
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) :
  Trace processor.SolanaPoolCpiRuntimeV1 (core.result.Result (core.result.Result Unit
    solana_program_error.ProgramError) solana_program_error.ProgramError)
  := do
  let magic ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) instruction_data { «end» := 4#usize }
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8))
      (Array.make 4#usize [ 65#u8, 83#u8, 56#u8, 73#u8 ]) ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s
  if b
  then
    let r ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, _) ←
        initializeTrace
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program_id accounts instruction_data val ()
      ok (core.result.Result.Ok r1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (core.result.Result Unit solana_program_error.ProgramError)
        (core.convert.FromSame solana_program_error.ProgramError) residual
  else
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8))
        (Array.make 4#usize [ 65#u8, 83#u8, 56#u8, 67#u8 ]) ()
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s1
    if b1
    then
      let r ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r1, _) ←
          checkpointTrace
            processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
            program_id accounts instruction_data val ()
        ok (core.result.Result.Ok r1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (core.result.Result Unit solana_program_error.ProgramError)
          (core.convert.FromSame solana_program_error.ProgramError) residual
    else
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8))
          (Array.make 4#usize [ 65#u8, 83#u8, 56#u8, 68#u8 ]) ()
      let b2 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s2
      if b2
      then
        let r ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r1, _) ←
            depositTrace
              processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
              program_id accounts instruction_data val ()
          ok (core.result.Result.Ok r1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (core.result.Result Unit solana_program_error.ProgramError)
            (core.convert.FromSame solana_program_error.ProgramError) residual
      else
        let s3 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8))
            (Array.make 4#usize [ 65#u8, 83#u8, 81#u8, 56#u8 ]) ()
        let b3 ←
          core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s3
        if b3
        then
          let r ← solana_clock.Clock.Insts.Solana_sysvarSysvar.get
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r1 ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (r2, _) ←
                AspisRefine.Pool.Combined30.run
                  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                  program_id accounts instruction_data val.slot val1 ()
              ok (core.result.Result.Ok r2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (core.result.Result Unit solana_program_error.ProgramError)
                (core.convert.FromSame solana_program_error.ProgramError)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (core.result.Result Unit solana_program_error.ProgramError)
              (core.convert.FromSame solana_program_error.ProgramError)
              residual
        else
          ok (core.result.Result.Ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData))

theorem dispatchTrace5_simulation
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) (log : List (Entry processor.SolanaPoolCpiRuntimeV1)) :
  Projects Prod.fst (dispatchTrace5 program_id accounts instruction_data log)
    (processor.dispatch_pool_instruction_v1 program_id accounts instruction_data) := by
  unfold dispatchTrace5 processor.dispatch_pool_instruction_v1
  terminal_project
  all_goals first
  | exact initializeTrace_simulation _ _ _ _ _ _ _
  | exact checkpointTrace_simulation _ _ _ _ _ _ _
  | exact depositTrace_simulation _ _ _ _ _ _ _
  | exact run_simulation _ _ _ _ _ _ _ _

#check @dispatchTrace5_simulation
#print axioms dispatchTrace5_simulation

def processTrace5
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) :
  Trace processor.SolanaPoolCpiRuntimeV1 (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  solana_program.program.set_return_data s
  let i ← processor.runtime_stack_height_v1
  let r ← processor.require_transaction_level_invocation_v1 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 := Slice.len instruction_data
    if i1 < 4#usize
    then
      ok (core.result.Result.Err
        solana_program_error.ProgramError.InvalidInstructionData)
    else
      let r1 ←
        dispatchTrace5 program_id accounts
          instruction_data
      match r1 with
      | core.result.Result.Ok result =>
        match result with
        | core.result.Result.Ok _ => ok (core.result.Result.Ok ())
        | core.result.Result.Err _ =>
          let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          solana_program.program.set_return_data s1
          ok result
      | core.result.Result.Err err => ok (core.result.Result.Err err)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame solana_program_error.ProgramError) residual

theorem processTrace5_simulation
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) (log : List (Entry processor.SolanaPoolCpiRuntimeV1)) :
  Projects Prod.fst (processTrace5 program_id accounts instruction_data log)
    (processor.process_instruction program_id accounts instruction_data) := by
  unfold processTrace5 processor.process_instruction
  terminal_project
  all_goals first
  | exact dispatchTrace5_simulation _ _ _ _

#check @processTrace5_simulation
#print axioms processTrace5_simulation

/-- An actual successful processor evaluation has a computed ordered combined
log. There are no call-log or write-log assumptions. -/
theorem process_success_logged
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (success : processor.process_instruction program accounts data = .ok (.Ok ())) :
    ∃ log, processTrace5 program accounts data [] = .ok (.Ok (),log) := by
  have hp := processTrace5_simulation program accounts data []
  unfold Projects at hp
  rw [success] at hp
  obtain ⟨⟨answer,log⟩,hc,he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  exact ⟨log, by simpa only [← ha] using hc⟩

set_option pp.fullNames true in
#check @process_success_logged
#print axioms process_success_logged
end
end AspisRefine.State.Log5
