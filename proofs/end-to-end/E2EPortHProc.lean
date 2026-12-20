import E2EPortHBase

/-!
# E2EPortHProc — the Pool entrypoint with the terminal host as a parameter

TARGET: landing `1fe32599635` + asm-glue `18b083f6a59` + f16-hparam `fa0e6ea0913` + e2e-close
`373f4f1abf5` + f16-porth `cea6379772e`; QUICK prover translation, 32-bit wasm page; Pool
translation `AspisX2`.  Branch `codex/f16-porth-20261210` (job f16-porth2).

`dispatchPoolV host` and `processInstructionV host` are the translated bodies of
`AspisX2.processor.dispatch_pool_instruction_v1` and `AspisX2.processor.process_instruction`
(`proofs/extracted/pool-v2-notes/src/AspisX2/Funs.lean`, copied verbatim) with ONE substitution each:
the terminal handler `pair_forest.process_pair_forest_terminal_v1` becomes e2e-close's
`processTerminalV host` (the same body over an arbitrary terminal host), and the entrypoint calls
`dispatchPoolV host`.  At the deployed runtime both are the originals (`rfl`, below); at world `H`
(`(oracleSpec dc lc H).host`) the verifier CPI of a terminal instruction runs the translated
verifier at oracle `H`.  `processAt7V host frozenSyscalls7` is `processInstructionV host` (`rfl`).

No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisE2E.OracleRow AspisRefine.Pool.InvocationEnv7

def dispatchPoolV (host : pair_forest.PairForestTerminalHostV1 Unit)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) :
  Result (core.result.Result (core.result.Result Unit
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
        pair_forest.process_pair_forest_initialize_with_runtime_v1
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
          pair_forest.process_pair_forest_checkpoint_with_runtime_v1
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
            pair_forest.process_pair_forest_deposit_with_runtime_v1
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
                processTerminalV host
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

def processInstructionV (host : pair_forest.PairForestTerminalHostV1 Unit)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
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
        dispatchPoolV host program_id accounts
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

theorem dispatchPoolV_solana :
    dispatchPoolV solanaSpec.host = processor.dispatch_pool_instruction_v1 := rfl

theorem processInstructionV_solana :
    processInstructionV solanaSpec.host = processor.process_instruction := rfl

/-- The frozen syscall environment of the env-parametric entrypoint is the plain entrypoint. -/
theorem processAt7V_frozen (host : pair_forest.PairForestTerminalHostV1 Unit) :
    processAt7V host frozenSyscalls7 = processInstructionV host := rfl

theorem dispatchAt7V_frozen (host : pair_forest.PairForestTerminalHostV1 Unit) :
    dispatchAt7V host frozenSyscalls7 = dispatchPoolV host := rfl

#print axioms dispatchPoolV_solana
#print axioms processInstructionV_solana
#print axioms processAt7V_frozen

end AspisE2E.PortH
