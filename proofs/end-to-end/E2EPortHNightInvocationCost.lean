import E2EPortH10Cost

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Cost

open Aeneas Aeneas.Std Result ControlFlow Error AspisX2
open AspisE2E.OracleRow AspisE2E.PoolCostF AspisE2E.PoolCostF.PortS
open AspisRefine.Pool.InvocationEnv7
open AspisContracts.CoreSliceIteratorModel

/-- The counted dispatcher of E2EPortH10Cost instantiated at the supplied
syscall results. The three counted handlers are the existing mirrors. -/
def dispatchCountedAt (sp : TerminalSpec) (env : InvocationSyscalls7)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) :
  CR (core.result.Result (core.result.Result Unit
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
    let r ← env.rent
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, _) ←
        AspisE2E.PoolCostF.C.pair_forest.process_pair_forest_initialize_with_runtime_v1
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
      let r ← env.rent
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r1, _) ←
          AspisE2E.PoolCostF.C.pair_forest.process_pair_forest_checkpoint_with_runtime_v1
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
        let r ← env.rent
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r1, _) ←
            AspisE2E.PoolCostF.C.pair_forest.process_pair_forest_deposit_with_runtime_v1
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
          let r ← env.clock
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r1 ← env.rent
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (r2, _) ←
                (processTerminalV sp.host)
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

def processCountedAt (sp : TerminalSpec) (env : InvocationSyscalls7)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) :
  CR (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  solana_program.program.set_return_data s
  let i ← env.stackHeight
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
        dispatchCountedAt sp env program_id accounts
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

theorem dispatchCountedAt_sim (sp : TerminalSpec) (env : InvocationSyscalls7)
    (view : FieldView2) (proj : FieldProjection2 view)
    (pid : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) :
    SimCost (dispatchCountedAt sp env pid accounts data)
      (dispatchAt7V sp.host env pid accounts data) 64 := by
  unfold dispatchCountedAt dispatchAt7V
  try dsimp only
  simcost_auto [sim_pair_forest_process_pair_forest_checkpoint_with_runtime_v1,
    sim_pair_forest_process_pair_forest_deposit_with_runtime_v1 view proj,
    sim_pair_forest_process_pair_forest_initialize_with_runtime_v1]

theorem processCountedAt_sim (sp : TerminalSpec) (env : InvocationSyscalls7)
    (view : FieldView2) (proj : FieldProjection2 view)
    (pid : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) :
    SimCost (processCountedAt sp env pid accounts data)
      (processAt7V sp.host env pid accounts data) 64 := by
  unfold processCountedAt processAt7V
  try dsimp only
  simcost_auto [dispatchCountedAt_sim sp env view proj]

theorem processCountedAt_frozen (sp : TerminalSpec) (sub : PoolSubmission) :
    processCountedAt sp frozenSyscalls7 sub.program_id sub.accounts sub.data =
      C.processor.PortS.process_instructionS sp sub.program_id sub.accounts sub.data := rfl

#print axioms dispatchCountedAt_sim
#print axioms processCountedAt_sim
#print axioms processCountedAt_frozen

end AspisE2E.PortH.Night.Cost
