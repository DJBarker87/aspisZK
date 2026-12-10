import PoolDispatchAndInit6
import RuntimePoolNestedOutcome15

/-!
Seventh pass (`gm-dsinv7`): Per-invocation dynamic syscall environment
(`InvocationSyscalls7`) in the refinement layer, eliminating the 0-argument
syscall constant clash without editing any frozen `AspisX2` translation file
in `SELECTION-RELEASE-20261208.tsv`.

In frozen `AspisX2`:
- `processor.runtime_stack_height_v1` is a 0-argument constant, called ONLY in
  `processor.process_instruction` (which immediately passes the height to
  `processor.require_transaction_level_invocation_v1 (stack_height : Usize)`).
- `solana_clock.Clock.Insts.Solana_sysvarSysvar.get` is a 0-argument constant,
  called ONLY in `processor.dispatch_pool_instruction_v1` (which passes
  `clock.slot` to `pair_forest.process_pair_forest_terminal_v1`).
- `solana_rent.Rent.Insts.Solana_sysvarSysvar.get` is a 0-argument constant,
  called in `processor.dispatch_pool_instruction_v1` to supply `rent` to all
  four handlers (`initialize`, `checkpoint`, `deposit`, `terminal`).
  (Note: `terminal` has ZERO internal `Rent.get` calls; frozen `AspisX2`
  PDA-creation helpers used on fresh-account creation paths of `initialize`,
  `checkpoint`, and `deposit` retain internal `Rent.get` calls, documented in
  the Task 4 audit.)

Because `processor.runtime_stack_height_v1` was a single constant, Pass 6's
`PoolRootEntrypoint6` (`process_instruction = .ok (.Ok ())`, forcing
`runtime_stack_height_v1 = .ok top`) clashed with `NestedPoolGate` (needing
`runtime_stack_height_v1 = .ok height` with `height ≠ top`), silently excluding
any sequence containing both a top-level Pool call and a nested Pool CPI (F4).

This module defines:
1. `InvocationSyscalls7` and `frozenSyscalls7`.
2. Per-invocation instantiations `dispatchAt7`, `processAt7`,
   `dispatchTraceAt7`, `processTraceAt7` — definitionally equal (`rfl`) to
   frozen `dispatch_pool_instruction_v1`, `process_instruction`,
   `dispatchTrace32`, `processTrace32` at `frozenSyscalls7`.
3. Simulation (`dispatchTraceAt7_simulation`, `processTraceAt7_simulation`) and
   exact 4-way dispatch inversion (`dispatchTraceAt7_cases`,
   `processTraceAt7_cases`, `processAt7_dispatch_faithful`) plus
   `processAt7_stackHeight_eq_top`.
4. Restated per-invocation whole-entrypoint faithfulness row
   `AspisContracts.RuntimeFaithfulPool33` (ADOPTED 9 Dec 2026 WITH CONDITIONS;
   reduces by `rfl` to `RuntimeFaithfulPool32` at `frozenSyscalls7`).
5. Per-invocation nested-CPI outcome row
   `AspisContracts.RuntimePoolNestedOutcome15At7` (ADOPTED 9 Dec 2026;
   per-invocation generalization of `AspisContracts.RuntimePoolNestedOutcome15`,
   reducing by `rfl` to `RuntimePoolNestedOutcome15` at `frozenSyscalls7`),
   with `nested_not_success7`, `nested_outcome_satisfier7`, and
   `nested_outcome_violator7`.
6. Logged write and lamport-transfer answer soundness (Pass 8, `gm-dsinv8`):
   `processTraceAt7_logged_writes_and_transfers_ok` and
   `processTrace32_logged_writes_and_transfers_ok`, proving that on any
   successful run every logged `.WRITE` and `.TRANSFER_LAMPORTS` entry's
   underlying call answered `Ok ()` (so `effect32` never applies a write or
   lamport transfer that did not happen).

Zero `sorry`, zero new axioms, zero `native_decide`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisRefine.Pool.InvocationEnv7

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Payment
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.NativeSol
open AspisSequenceInvariants.DispatchInit6

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Per-Invocation Dynamic Syscall Environment -/

/-- Per-invocation dynamic syscall values supplied by the Solana runtime for one
Pool invocation (top-level root or nested CPI):
- `stackHeight`: response of `sol_get_stack_height` (`runtime_stack_height_v1`),
  equal to `TRANSACTION_LEVEL_STACK_HEIGHT` at top level and strictly different
  at nested CPI frames;
- `clock`: response of `Clock::get()`, varying across slots/transactions;
- `rent`: response of `Rent::get()` at the dispatcher boundary. -/
structure InvocationSyscalls7 where
  stackHeight : Result Std.Usize
  clock : Result (core.result.Result solana_clock.Clock solana_program_error.ProgramError)
  rent : Result (core.result.Result solana_rent.Rent solana_program_error.ProgramError)

/-- Canonical frozen-constant environment recovering the exact frozen `AspisX2`
0-argument constants. -/
def frozenSyscalls7 : InvocationSyscalls7 :=
  { stackHeight := processor.runtime_stack_height_v1
    clock := solana_clock.Clock.Insts.Solana_sysvarSysvar.get
    rent := solana_rent.Rent.Insts.Solana_sysvarSysvar.get }

/-! ## 2. Per-Invocation Instantiations of `dispatch_pool_instruction_v1` & `process_instruction` -/

/-- Exact per-invocation instantiation of `processor.dispatch_pool_instruction_v1`,
reading `env.clock` and `env.rent` instead of the 0-argument constants. Calls
the four frozen `AspisX2` handlers unchanged. -/
def dispatchAt7 (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) :
    Result (core.result.Result (core.result.Result Unit
      solana_program_error.ProgramError) solana_program_error.ProgramError) := do
  let magic ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) instruction_data { «end» := 4#usize }
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8))
      (Array.make 4#usize [ 65#u8, 83#u8, 56#u8, 73#u8 ]) ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s
  if b then
    let r ← env.rent
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, _) ←
        pair_forest.process_pair_forest_initialize_with_runtime_v1
          solana program_id accounts instruction_data val ()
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
    if b1 then
      let r ← env.rent
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r1, _) ←
          pair_forest.process_pair_forest_checkpoint_with_runtime_v1
            solana program_id accounts instruction_data val ()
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
      if b2 then
        let r ← env.rent
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r1, _) ←
            pair_forest.process_pair_forest_deposit_with_runtime_v1
              solana program_id accounts instruction_data val ()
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
        let b3 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s3
        if b3 then
          let r ← env.clock
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r1 ← env.rent
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (r2, _) ←
                pair_forest.process_pair_forest_terminal_v1
                  solana program_id accounts instruction_data val.slot val1 ()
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

/-- Exact per-invocation instantiation of `processor.process_instruction`,
reading `env.stackHeight` (and passing it directly to the frozen
`processor.require_transaction_level_invocation_v1`) and dispatching via
`dispatchAt7 env`. -/
def processAt7 (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) :
    Result (core.result.Result Unit solana_program_error.ProgramError) := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  solana_program.program.set_return_data s
  let i ← env.stackHeight
  let r ← processor.require_transaction_level_invocation_v1 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 := Slice.len instruction_data
    if i1 < 4#usize then
      ok (core.result.Result.Err
        solana_program_error.ProgramError.InvalidInstructionData)
    else
      let r1 ← dispatchAt7 env program_id accounts instruction_data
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

/-- Definitional agreement: at `frozenSyscalls7`, `dispatchAt7` IS
`processor.dispatch_pool_instruction_v1`. -/
theorem dispatchAt7_frozen
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) :
    dispatchAt7 frozenSyscalls7 program_id accounts instruction_data =
      processor.dispatch_pool_instruction_v1 program_id accounts instruction_data :=
  rfl

/-- Definitional agreement: at `frozenSyscalls7`, `processAt7` IS
`processor.process_instruction`. -/
theorem processAt7_frozen
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) :
    processAt7 frozenSyscalls7 program_id accounts instruction_data =
      processor.process_instruction program_id accounts instruction_data :=
  rfl

/-! ## 3. Per-Invocation Logged Traces (`dispatchTraceAt7`, `processTraceAt7`) & Simulation -/

def dispatchTraceAt7 (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) :
    Trace32 processor.SolanaPoolCpiRuntimeV1
      (core.result.Result (core.result.Result Unit solana_program_error.ProgramError)
        solana_program_error.ProgramError) := do
  let magic ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      instruction_data { «end» := 4#usize }
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8))
      (Array.make 4#usize [ 65#u8, 83#u8, 56#u8, 73#u8 ]) ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s
  if b then
    let r ← env.rent
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, _) ← initializeTrace32 solana program_id accounts instruction_data val ()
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
    if b1 then
      let r ← env.rent
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r1, _) ← checkpointTrace32 solana program_id accounts instruction_data val ()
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
      if b2 then
        let r ← env.rent
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r1, _) ← depositTrace32 solana program_id accounts instruction_data val ()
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
        let b3 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s3
        if b3 then
          let r ← env.clock
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r1 ← env.rent
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (r2, _) ← run32 solana program_id accounts instruction_data val.slot val1 ()
              ok (core.result.Result.Ok r2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (core.result.Result Unit solana_program_error.ProgramError)
                (core.convert.FromSame solana_program_error.ProgramError) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (core.result.Result Unit solana_program_error.ProgramError)
              (core.convert.FromSame solana_program_error.ProgramError) residual
        else
          ok (core.result.Result.Ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData))

def processTraceAt7 (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) :
    Trace32 processor.SolanaPoolCpiRuntimeV1
      (core.result.Result Unit solana_program_error.ProgramError) := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  solana_program.program.set_return_data s
  let i ← env.stackHeight
  let r ← processor.require_transaction_level_invocation_v1 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 := Slice.len instruction_data
    if i1 < 4#usize then
      ok (core.result.Result.Err solana_program_error.ProgramError.InvalidInstructionData)
    else
      let r1 ← dispatchTraceAt7 env program_id accounts instruction_data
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

theorem dispatchTraceAt7_frozen
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) :
    dispatchTraceAt7 frozenSyscalls7 program_id accounts instruction_data =
      dispatchTrace32 program_id accounts instruction_data :=
  rfl

theorem processTraceAt7_frozen
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) :
    processTraceAt7 frozenSyscalls7 program_id accounts instruction_data =
      processTrace32 program_id accounts instruction_data :=
  rfl

theorem dispatchTraceAt7_simulation (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) :
    Projects Prod.fst (dispatchTraceAt7 env program_id accounts instruction_data log)
      (dispatchAt7 env program_id accounts instruction_data) := by
  unfold dispatchTraceAt7 dispatchAt7
  trace32_project
  all_goals first
  | (unfold initializeTrace32; apply liftTrace30_projects; exact initializeTrace_simulation _ _ _ _ _ _ _)
  | (unfold checkpointTrace32; apply liftTrace30_projects; exact checkpointTrace_simulation _ _ _ _ _ _ _)
  | (unfold depositTrace32; apply liftTrace30_projects; exact depositTrace_simulation _ _ _ _ _ _ _)
  | exact run32_simulation _ _ _ _ _ _ _ _

theorem processTraceAt7_simulation (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) :
    Projects Prod.fst (processTraceAt7 env program_id accounts instruction_data log)
      (processAt7 env program_id accounts instruction_data) := by
  unfold processTraceAt7 processAt7
  trace32_project
  all_goals exact dispatchTraceAt7_simulation env _ _ _ _

theorem processAt7_success_logged (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (success : processAt7 env program accounts data = .ok (.Ok ())) :
    ∃ log, processTraceAt7 env program accounts data [] = .ok (.Ok (), log) := by
  have hp := processTraceAt7_simulation env program accounts data []
  unfold Projects at hp
  rw [success] at hp
  obtain ⟨⟨answer, log⟩, hc, he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  exact ⟨log, by simpa only [← ha] using hc⟩

/-! ## 4. Restated Per-Invocation Contracts (`RuntimeFaithfulPool33` & `RuntimePoolNestedOutcome15At7`) -/

end AspisRefine.Pool.InvocationEnv7

namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32 AspisRefine.NativeSol
open AspisRefine.Pool.InvocationEnv7

/-- ADOPTED 9 Dec 2026 WITH CONDITIONS (gm-dsinv8).
Per-invocation generalization of `AspisContracts.RuntimeFaithfulPool32`:
parameterizes whole-entrypoint faithfulness by the invocation's syscall
environment `env : InvocationSyscalls7` (stack height, `Clock`, `Rent`),
covering all four handlers (`initialize`, `checkpoint`, `deposit`, `terminal`
— SPL Token and Native SOL).
By `processTraceAt7_logged_writes_and_transfers_ok` (and
`processTrace32_logged_writes_and_transfers_ok` at `frozenSyscalls7`), on any
successful top-level Pool invocation every logged `.WRITE` and
`.TRANSFER_LAMPORTS` entry's underlying call answered `Ok ()`, so `effect32`
never applies a write or lamport transfer that did not happen.
At `env = frozenSyscalls7`, reduces DEFINITIONALLY (`rfl`) to
`AspisContracts.RuntimeFaithfulPool32`. -/
def _root_.AspisContracts.RuntimeFaithfulPool33
    (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (lamportPost : TransferLamportsPostState)
    (root : Execution21) : Prop :=
  root.RootSuccess → ∀ log,
    processTraceAt7 env program accounts data [] = .ok (.Ok (), log) →
    Endpoint32 unsigned signed verifier writePost lamportPost log root

/-- ADOPTED 9 Dec 2026 (gm-dsinv8).
Per-invocation generalization of `AspisContracts.RuntimePoolNestedOutcome15`
(originally adopted 9 Dec 2026), lifting the 0-arg constant
`processor.runtime_stack_height_v1` to per-invocation `env.stackHeight` so
top-level Pool calls and nested Pool CPIs coexist in one sequence.
At `env = frozenSyscalls7`, reduces DEFINITIONALLY (`rfl`) to
`AspisContracts.RuntimePoolNestedOutcome15`. -/
def _root_.AspisContracts.RuntimePoolNestedOutcome15At7
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (height top : Usize) : Execution21 → Prop
  | .call ix accounts _ _ _ success _ =>
      ix.program_id = pool →
      env.stackHeight = .ok height →
      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
      height ≠ top → success = true →
      processAt7 env pool accounts ix.data.slice = .ok (.Ok ())
  | _ => True

end AspisX2

namespace AspisRefine.Pool.InvocationEnv7

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Payment
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.NativeSol
open AspisSequenceInvariants.DispatchInit6

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem RuntimeFaithfulPool33_frozen
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) (root : Execution21) :
    AspisContracts.RuntimeFaithfulPool33 frozenSyscalls7 program accounts data u s v w lp root =
      AspisContracts.RuntimeFaithfulPool32 program accounts data u s v w lp root :=
  rfl

theorem RuntimePoolNestedOutcome15At7_frozen
    (pool : solana_pubkey.Pubkey) (height top : Usize) (e : Execution21) :
    AspisContracts.RuntimePoolNestedOutcome15At7 frozenSyscalls7 pool height top e =
      AspisContracts.RuntimePoolNestedOutcome15 pool height top e := by
  cases e <;> rfl

theorem pool_satisfier33 (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (lamportPost : TransferLamportsPostState)
    (entry : PhysicalAccountState) (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (h : processTraceAt7 env program accounts data [] = .ok (.Ok (), log)) :
    AspisContracts.RuntimeFaithfulPool33 env program accounts data
      unsigned signed verifier writePost lamportPost
      (.call ix accounts signers entry
        (fold32 unsigned signed verifier writePost lamportPost entry log)
        true (.atom entry (fold32 unsigned signed verifier writePost lamportPost entry log))) := by
  intro _ log' h'
  have he := Result.ok_injective (h.symm.trans h')
  have hl := congrArg Prod.snd he
  dsimp only at hl
  subst log'
  rfl

/-! ## 5. Exact 4-Way Entrypoint Dispatch & Top-Level Stack-Height Inversion -/

private theorem from_residual_ne_ok_i7 {T E F : Type}
    (inst : core.convert.From F E) (err : E) (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst
      (core.result.Result.Err err) ≠ .ok (.Ok v) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective h

private theorem bind_plain32_inv_i7 {R α β : Type}
    (m : Result α) (f : α → Trace32 R β)
    (s : List (Entry32 R)) (b : β) (sOut : List (Entry32 R))
    (h : StateT.bind (plain32 m) f s = .ok (b, sOut)) :
    ∃ a, m = .ok a ∧ f a s = .ok (b, sOut) := by
  unfold StateT.bind plain32 at h
  obtain ⟨⟨a, s'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a', hm', heq⟩ := bind_ok_inv _ _ _ hm
  cases Result.ok_injective heq
  exact ⟨a, hm', hf⟩

private theorem bind_trace32_inv_i7 {R α β : Type}
    (t : Trace32 R α) (f : α → Trace32 R β)
    (s : List (Entry32 R)) (b : β) (sOut : List (Entry32 R))
    (h : StateT.bind t f s = .ok (b, sOut)) :
    ∃ a s', t s = .ok (a, s') ∧ f a s' = .ok (b, sOut) := by
  unfold StateT.bind at h
  obtain ⟨⟨a, s'⟩, ht, hf⟩ := bind_ok_inv _ _ _ h
  exact ⟨a, s', ht, hf⟩

private theorem plain32_ok_inv_i7 {R α : Type} (m : Result α) (s s' : List (Entry32 R)) (a : α)
    (h : plain32 m s = .ok (a, s')) : m = .ok a ∧ s' = s := by
  unfold plain32 at h
  obtain ⟨a', hm, heq⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective heq
  exact ⟨hm, rfl⟩

private theorem proj_trace30_ok_i7 {R : Type}
    {t : Trace R ((core.result.Result Unit solana_program_error.ProgramError) × R)}
    {m : Result ((core.result.Result Unit solana_program_error.ProgramError) × R)}
    {rOut : R} {log30 : List (Entry R)}
    (hSim : Projects Prod.fst (t []) m)
    (hTr : t [] = .ok ((.Ok (), rOut), log30)) :
    m = .ok (.Ok (), rOut) := by
  unfold Projects at hSim
  rw [hTr] at hSim
  simpa only [bind_ok] using hSim.symm

private theorem proj_trace32_ok_i7 {R : Type}
    {t : Trace32 R ((core.result.Result Unit solana_program_error.ProgramError) × R)}
    {m : Result ((core.result.Result Unit solana_program_error.ProgramError) × R)}
    {rOut : R} {log : List (Entry32 R)}
    (hSim : Projects Prod.fst (t []) m)
    (hTr : t [] = .ok ((.Ok (), rOut), log)) :
    m = .ok (.Ok (), rOut) := by
  unfold Projects at hSim
  rw [hTr] at hSim
  simpa only [bind_ok] using hSim.symm

/-- Result of inverting a successful `dispatchTraceAt7` / `processTraceAt7` call:
EXACTLY ONE of the four real Pool handlers ran using the invocation's own
`env.clock` and `env.rent`. -/
inductive DispatchedPoolHandlerAt7
    (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) : Prop where
  | init (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : initializeTrace solana program accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hLog : log = log30.map liftEntry30)
      (hProc : pair_forest.process_pair_forest_initialize_with_runtime_v1 solana program accounts
        data rent () = .ok (.Ok (), ())) :
      DispatchedPoolHandlerAt7 env program accounts data log
  | checkpoint (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : checkpointTrace solana program accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hLog : log = log30.map liftEntry30)
      (hProc : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 solana program accounts
        data rent () = .ok (.Ok (), ())) :
      DispatchedPoolHandlerAt7 env program accounts data log
  | deposit (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : depositTrace solana program accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hLog : log = log30.map liftEntry30)
      (hProc : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana program accounts
        data rent () = .ok (.Ok (), ())) :
      DispatchedPoolHandlerAt7 env program accounts data log
  | terminal (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (hClock : env.clock = .ok (.Ok clock))
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : run32 solana program accounts data clock.slot rent () [] = .ok ((.Ok (), ()), log))
      (hProc : pair_forest.process_pair_forest_terminal_v1 solana program accounts
        data clock.slot rent () = .ok (.Ok (), ())) :
      DispatchedPoolHandlerAt7 env program accounts data log

theorem dispatchTraceAt7_cases (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : dispatchTraceAt7 env program accounts data [] = .ok (.Ok (.Ok ()), log)) :
    DispatchedPoolHandlerAt7 env program accounts data log := by
  unfold dispatchTraceAt7 at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨magic, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
  obtain ⟨s0, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
  obtain ⟨b, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
    obtain ⟨cf, hcf, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
    cases r with
    | Err e =>
      have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
      subst cf
      obtain ⟨hBad, _⟩ := plain32_ok_inv_i7 _ _ _ _ h
      exact absurd hBad (from_residual_ne_ok_i7 _ _ _)
    | Ok rent =>
      have hcfEq : cf = .Continue rent := Result.ok_injective hcf.symm
      subst cf
      obtain ⟨⟨r1, rtOut⟩, log1, hTr, h⟩ := bind_trace32_inv_i7 _ _ _ _ _ h
      obtain ⟨hOk, hLogEq⟩ := plain32_ok_inv_i7 _ _ _ _ h
      have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
      subst hr1; subst hLogEq
      cases rtOut
      obtain ⟨log30, hTr30, hMap⟩ := liftTrace30_inv _ [] log _ hTr
      simp only [List.nil_append] at hMap
      exact .init rent log30 hr hTr30 hMap
        (proj_trace30_ok_i7 (initializeTrace_simulation solana program accounts data rent () []) hTr30)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s1, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
    obtain ⟨b1, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨r, hr, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
      obtain ⟨cf, hcf, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
      cases r with
      | Err e =>
        have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
        subst cf
        obtain ⟨hBad, _⟩ := plain32_ok_inv_i7 _ _ _ _ h
        exact absurd hBad (from_residual_ne_ok_i7 _ _ _)
      | Ok rent =>
        have hcfEq : cf = .Continue rent := Result.ok_injective hcf.symm
        subst cf
        obtain ⟨⟨r1, rtOut⟩, log1, hTr, h⟩ := bind_trace32_inv_i7 _ _ _ _ _ h
        obtain ⟨hOk, hLogEq⟩ := plain32_ok_inv_i7 _ _ _ _ h
        have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
        subst hr1; subst hLogEq
        cases rtOut
        obtain ⟨log30, hTr30, hMap⟩ := liftTrace30_inv _ [] log _ hTr
        simp only [List.nil_append] at hMap
        exact .checkpoint rent log30 hr hTr30 hMap
          (proj_trace30_ok_i7 (checkpointTrace_simulation solana program accounts data rent () []) hTr30)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s2, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
      obtain ⟨b2, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
      cases b2 with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨r, hr, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
        obtain ⟨cf, hcf, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
        cases r with
        | Err e =>
          have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
          subst cf
          obtain ⟨hBad, _⟩ := plain32_ok_inv_i7 _ _ _ _ h
          exact absurd hBad (from_residual_ne_ok_i7 _ _ _)
        | Ok rent =>
          have hcfEq : cf = .Continue rent := Result.ok_injective hcf.symm
          subst cf
          obtain ⟨⟨r1, rtOut⟩, log1, hTr, h⟩ := bind_trace32_inv_i7 _ _ _ _ _ h
          obtain ⟨hOk, hLogEq⟩ := plain32_ok_inv_i7 _ _ _ _ h
          have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
          subst hr1; subst hLogEq
          cases rtOut
          obtain ⟨log30, hTr30, hMap⟩ := liftTrace30_inv _ [] log _ hTr
          simp only [List.nil_append] at hMap
          exact .deposit rent log30 hr hTr30 hMap
            (proj_trace30_ok_i7 (depositTrace_simulation solana program accounts data rent () []) hTr30)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s3, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
        obtain ⟨b3, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
        cases b3 with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨r, hr, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
          obtain ⟨cf, hcf, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
          cases r with
          | Err e =>
            have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
            subst cf
            obtain ⟨hBad, _⟩ := plain32_ok_inv_i7 _ _ _ _ h
            exact absurd hBad (from_residual_ne_ok_i7 _ _ _)
          | Ok clock =>
            have hcfEq : cf = .Continue clock := Result.ok_injective hcf.symm
            subst cf
            obtain ⟨r1, hr1, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
            obtain ⟨cf1, hcf1, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
            cases r1 with
            | Err e =>
              have hcf1Eq : cf1 = .Break (.Err e) := Result.ok_injective hcf1.symm
              subst cf1
              obtain ⟨hBad, _⟩ := plain32_ok_inv_i7 _ _ _ _ h
              exact absurd hBad (from_residual_ne_ok_i7 _ _ _)
            | Ok rent =>
              have hcf1Eq : cf1 = .Continue rent := Result.ok_injective hcf1.symm
              subst cf1
              obtain ⟨⟨r2, rtOut⟩, log1, hTr, h⟩ := bind_trace32_inv_i7 _ _ _ _ _ h
              obtain ⟨hOk, hLogEq⟩ := plain32_ok_inv_i7 _ _ _ _ h
              have hr2 : r2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
              subst hr2; subst hLogEq
              cases rtOut
              exact .terminal clock rent hr hr1 hTr
                (proj_trace32_ok_i7 (run32_simulation solana program accounts data clock.slot rent () []) hTr)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hBad, _⟩ := plain32_ok_inv_i7 _ _ _ _ h
          cases core.result.Result.Ok.inj (Result.ok_injective hBad)

theorem processTraceAt7_cases (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : processTraceAt7 env program accounts data [] = .ok (.Ok (), log)) :
    DispatchedPoolHandlerAt7 env program accounts data log := by
  unfold processTraceAt7 at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
    SeqRight.seqRight] at h
  obtain ⟨_, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
  obtain ⟨r, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
  cases r with
  | Err e =>
    have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
    subst cf
    obtain ⟨hBad, _⟩ := plain32_ok_inv_i7 _ _ _ _ h
    exact absurd hBad (from_residual_ne_ok_i7 _ _ _)
  | Ok u =>
    have hcfEq : cf = .Continue u := Result.ok_injective hcf.symm
    subst cf
    by_cases hLt : Slice.len data < 4#usize
    · simp only [hLt, ↓reduceIte] at h
      obtain ⟨hBad, _⟩ := plain32_ok_inv_i7 _ _ _ _ h
      cases Result.ok_injective hBad
    · simp only [hLt, ↓reduceIte] at h
      obtain ⟨r1, log1, hDisp, h⟩ := bind_trace32_inv_i7 _ _ _ _ _ h
      cases r1 with
      | Err e =>
        obtain ⟨hBad, _⟩ := plain32_ok_inv_i7 _ _ _ _ h
        cases Result.ok_injective hBad
      | Ok res =>
        cases res with
        | Ok u1 =>
          cases u1
          obtain ⟨_, hLogEq⟩ := plain32_ok_inv_i7 _ _ _ _ h
          subst hLogEq
          exact dispatchTraceAt7_cases env program accounts data log hDisp
        | Err e =>
          obtain ⟨_, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain32_inv_i7 _ _ _ _ _ h
          obtain ⟨hBad, _⟩ := plain32_ok_inv_i7 _ _ _ _ h
          cases Result.ok_injective hBad

/-- Unified per-invocation 4-way dispatch + derived per-handler faithfulness
from `processAt7 env` and `RuntimeFaithfulPool33 env`. -/
theorem processAt7_dispatch_faithful (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : TransferLamportsPostState)
    (root : Execution21)
    (hProc : processAt7 env program accounts data = .ok (.Ok ()))
    (hFaith : AspisContracts.RuntimeFaithfulPool33 env program accounts data u s v w lamportPost root) :
    (∃ rent,
      pair_forest.process_pair_forest_initialize_with_runtime_v1 solana program accounts data rent () =
        .ok (.Ok (), ()) ∧
      FaithfulLogs6
        (fun log30 => ∃ outR, initializeTrace solana program accounts data rent () [] = .ok ((.Ok (), outR), log30))
        u s v w root) ∨
    (∃ rent,
      pair_forest.process_pair_forest_checkpoint_with_runtime_v1 solana program accounts data rent () =
        .ok (.Ok (), ()) ∧
      FaithfulLogs6
        (fun log30 => ∃ outR, checkpointTrace solana program accounts data rent () [] = .ok ((.Ok (), outR), log30))
        u s v w root) ∨
    (∃ rent,
      pair_forest.process_pair_forest_deposit_with_runtime_v1 solana program accounts data rent () =
        .ok (.Ok (), ()) ∧
      FaithfulLogs6
        (fun log30 => ∃ outR, depositTrace solana program accounts data rent () [] = .ok ((.Ok (), outR), log30))
        u s v w root) ∨
    (∃ slot rent,
      env.rent = .ok (.Ok rent) ∧
      pair_forest.process_pair_forest_terminal_v1 solana program accounts data slot rent () =
        .ok (.Ok (), ()) ∧
      AspisContracts.RuntimeFaithful32 solana program accounts data slot rent () u s v w lamportPost root) := by
  obtain ⟨log, hTr⟩ := processAt7_success_logged env program accounts data hProc
  cases processTraceAt7_cases env program accounts data log hTr with
  | init rent log30 _ hInit hLogEq hInitProc =>
    left
    refine ⟨rent, hInitProc, fun hSucc log30' ⟨outR, hInit'⟩ => ?_⟩
    have hSame : log30' = log30 := congrArg Prod.snd (Result.ok_injective (hInit'.symm.trans hInit))
    rw [hSame]
    have hEnd := hFaith hSucc log hTr
    unfold Endpoint32 at hEnd
    unfold Endpoint
    rw [hEnd, hLogEq, fold32_map_liftEntry30]
  | checkpoint rent log30 _ hChk hLogEq hChkProc =>
    right; left
    refine ⟨rent, hChkProc, fun hSucc log30' ⟨outR, hChk'⟩ => ?_⟩
    have hSame : log30' = log30 := congrArg Prod.snd (Result.ok_injective (hChk'.symm.trans hChk))
    rw [hSame]
    have hEnd := hFaith hSucc log hTr
    unfold Endpoint32 at hEnd
    unfold Endpoint
    rw [hEnd, hLogEq, fold32_map_liftEntry30]
  | deposit rent log30 _ hDep hLogEq hDepProc =>
    right; right; left
    refine ⟨rent, hDepProc, fun hSucc log30' ⟨outR, hDep'⟩ => ?_⟩
    have hSame : log30' = log30 := congrArg Prod.snd (Result.ok_injective (hDep'.symm.trans hDep))
    rw [hSame]
    have hEnd := hFaith hSucc log hTr
    unfold Endpoint32 at hEnd
    unfold Endpoint
    rw [hEnd, hLogEq, fold32_map_liftEntry30]
  | terminal clock rent _ hRent hRun hTermProc =>
    right; right; right
    refine ⟨clock.slot, rent, hRent, hTermProc, fun hSucc after' log' hRun' => ?_⟩
    have hSame : log' = log := congrArg Prod.snd (Result.ok_injective (hRun'.symm.trans hRun))
    rw [hSame]
    exact hFaith hSucc log hTr

/-- Every succeeding `processAt7 env` invocation MUST have observed
`env.stackHeight = .ok top` whenever `TRANSACTION_LEVEL_STACK_HEIGHT = .ok top`. -/
theorem processAt7_stackHeight_eq_top (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (top : Usize)
    (hTop : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (hProc : processAt7 env program accounts data = .ok (.Ok ())) :
    env.stackHeight = .ok top := by
  unfold processAt7 at hProc
  obtain ⟨_, _, hProc⟩ := bind_ok_inv _ _ _ hProc
  obtain ⟨_, _, hProc⟩ := bind_ok_inv _ _ _ hProc
  obtain ⟨i, hi, hProc⟩ := bind_ok_inv _ _ _ hProc
  obtain ⟨r, hr, hProc⟩ := bind_ok_inv _ _ _ hProc
  obtain ⟨cf, hcf, hProc⟩ := bind_ok_inv _ _ _ hProc
  unfold processor.require_transaction_level_invocation_v1 at hr
  rw [hTop, bind_ok] at hr
  by_cases hEq : i = top
  · subst hEq; exact hi
  · exfalso
    have hBne : (i != top) = true := bne_iff_ne.mpr hEq
    rw [hBne] at hr
    simp only [↓reduceIte] at hr
    obtain ⟨pe, _, hErr⟩ := bind_ok_inv _ _ _ hr
    have hrEq : r = .Err pe := Result.ok_injective hErr.symm
    subst hrEq
    have hcfEq : cf = .Break (.Err pe) := Result.ok_injective hcf.symm
    subst cf
    exact from_residual_ne_ok_i7 _ _ _ hProc

/-! ## 6. Per-Invocation Nested-CPI Rejection (`nested_not_success7` & `nested_outcome_violator7`) -/

/-- Any Pool invocation with per-invocation stack height `height ≠ top` is
rejected by the frozen `processor.require_transaction_level_invocation_v1` gate
before dispatch. -/
theorem nested_not_success7 (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (height top : Usize)
    (stack : env.stackHeight = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top) :
    processAt7 env program accounts data ≠ .ok (.Ok ()) := by
  intro hProc
  have hTopEq := processAt7_stackHeight_eq_top env program accounts data top constant hProc
  exact nested (Result.ok_injective (stack.symm.trans hTopEq))

/-- Instrumented trace counterpart of `nested_not_success7`. -/
theorem nested_no_success_log7 (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (height top : Usize)
    (stack : env.stackHeight = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) :
    processTraceAt7 env program accounts data [] ≠ .ok (.Ok (), log) := by
  intro computed
  have projected := processTraceAt7_simulation env program accounts data []
  rw [computed] at projected
  have source : .ok (.Ok ()) = processAt7 env program accounts data := by
    simpa only [Projects, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok] using projected
  exact nested_not_success7 env program accounts data height top stack constant nested source.symm

/-- Failed calls (`success = false`) satisfy `RuntimePoolNestedOutcome15At7`
independently of any endpoint, body, or global syscall constant. -/
theorem nested_outcome_satisfier7 (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (height top : Usize)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before tentative : PhysicalAccountState)
    (body : Execution21) :
    AspisContracts.RuntimePoolNestedOutcome15At7 env pool height top
      (.call ix accounts signers before tentative false body) := by
  intro _ _ _ _ impossible
  cases impossible

/-- Every purported raw-successful nested Pool CPI (`success = true`) violates
`RuntimePoolNestedOutcome15At7` whenever `env.stackHeight = .ok height` with
`height ≠ top`. -/
theorem nested_outcome_violator7 (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (height top : Usize)
    (stack : env.stackHeight = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before tentative : PhysicalAccountState) (body : Execution21) :
    ¬ AspisContracts.RuntimePoolNestedOutcome15At7 env pool height top
      (.call ix accounts signers before tentative true body) := by
  intro row
  exact nested_not_success7 env pool accounts ix.data.slice height top stack constant nested
    (row program stack constant nested rfl)

/-- Conditional closure of one nested Pool frame: `success = false` and
`post = before`. -/
theorem nested_effective_identity7 (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (height top : Usize)
    (stack : env.stackHeight = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before tentative : PhysicalAccountState) (success : Bool) (body : Execution21)
    (row : AspisContracts.RuntimePoolNestedOutcome15At7 env pool height top
      (.call ix accounts signers before tentative success body)) :
    success = false ∧
      (Execution21.call ix accounts signers before tentative success body).post = before := by
  cases success with
  | false => exact ⟨rfl, rfl⟩
  | true =>
    exact False.elim (nested_outcome_violator7 env pool height top stack constant nested
      ix program accounts signers before tentative body row)

/-! ## 7. Logged Write and Lamport-Transfer Answer Soundness (Pass 8, `gm-dsinv8`)

Proves Condition 1 of the owner's 9 Dec 2026 adoption of
`AspisContracts.RuntimeFaithfulPool33`: on any successful run
(`processTraceAt7 env program accounts data [] = .ok (.Ok (), log)`, and
correspondingly `processTrace32` at `frozenSyscalls7`), every logged
`.WRITE` and `.TRANSFER_LAMPORTS` entry's recorded answer and underlying
call answered `Ok ()`, so `Faithful32.effect32` never applies a data write
or lamport transfer that did not happen. -/

def WriteOk30 {R : Type} : Entry R → Prop
  | .pool _ => True
  | .verifier _ => True
  | .WRITE account start stop bytes answer =>
      answer = .Ok () ∧
      account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())

def WriteAndTransferOk32 {R : Type} : Entry32 R → Prop
  | .pool _ => True
  | .verifier _ => True
  | .WRITE account start stop bytes answer =>
      answer = .Ok () ∧
      account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())
  | .TRANSFER_LAMPORTS fromAcc toAcc amount answer =>
      answer = .Ok () ∧
      account_write.transfer_lamports_v1 fromAcc toAcc amount = .ok (.Ok ())

private theorem liftEntry30_writeOk {R : Type} (e : Entry R) (h : WriteOk30 e) :
    WriteAndTransferOk32 (liftEntry30 e) := by
  cases e <;> exact h

private theorem bind_plain30_inv {R α β : Type}
    (m : Result α) (f : α → Trace R β)
    (s : List (Entry R)) (b : β) (sOut : List (Entry R))
    (h : StateT.bind (plain m) f s = .ok (b, sOut)) :
    ∃ a, m = .ok a ∧ f a s = .ok (b, sOut) := by
  unfold StateT.bind plain at h
  obtain ⟨⟨a, s'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a', hm', heq⟩ := bind_ok_inv _ _ _ hm
  cases Result.ok_injective heq
  exact ⟨a, hm', hf⟩

private theorem bind_trace30_inv {R α β : Type}
    (t : Trace R α) (f : α → Trace R β)
    (s : List (Entry R)) (b : β) (sOut : List (Entry R))
    (h : StateT.bind t f s = .ok (b, sOut)) :
    ∃ a s', t s = .ok (a, s') ∧ f a s' = .ok (b, sOut) := by
  unfold StateT.bind at h
  obtain ⟨⟨a, s'⟩, ht, hf⟩ := bind_ok_inv _ _ _ h
  exact ⟨a, s', ht, hf⟩

private theorem plain30_ok_inv {R α : Type} (m : Result α) (s s' : List (Entry R)) (a : α)
    (h : plain m s = .ok (a, s')) : m = .ok a ∧ s' = s := by
  unfold plain at h
  obtain ⟨a', hm, heq⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective heq
  exact ⟨hm, rfl⟩

private theorem write30_inv {R : Type}
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (init out : List (Entry R))
    (ans : core.result.Result Unit solana_program_error.ProgramError)
    (h : AspisRefine.Pool.Combined30.write account start stop bytes init = .ok (ans, out)) :
    account_write.write_account_data_v1 account start stop bytes = .ok ans ∧
    out = init ++ [.WRITE account start stop bytes ans] := by
  unfold AspisRefine.Pool.Combined30.write emit at h
  obtain ⟨a, ha, heq⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective heq
  exact ⟨ha, rfl⟩

private theorem write30_ok_preserves {R : Type}
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (init out : List (Entry R))
    (h : AspisRefine.Pool.Combined30.write account start stop bytes init = .ok (.Ok (), out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  obtain ⟨hCall, rfl⟩ := write30_inv account start stop bytes init out (.Ok ()) h
  intro e he
  rcases List.mem_append.mp he with he1 | he2
  · exact hInit e he1
  · simp only [List.mem_singleton] at he2
    subst he2
    exact ⟨rfl, hCall⟩

private theorem collect_preserves_writeOk {R A S E : Type}
    (f : Result (A × (S × List E))) (record : E → Entry R)
    (hRec : ∀ x, WriteOk30 (record x))
    (init out : List (Entry R)) (res : A × S)
    (h : collect f record init = .ok (res, out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold collect at h
  obtain ⟨⟨a, s, calls⟩, _, heq⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at heq
  cases Result.ok_injective heq
  intro e he
  rcases List.mem_append.mp he with he1 | he2
  · exact hInit e he1
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp he2
    exact hRec x

private theorem rootWrites_writeOk {R : Type}
    (page : solana_account_info.AccountInfo) (w : pair_forest.RootPageWriteV1)
    (init out : List (Entry R))
    (h : rootWrites page w init = .ok (.Ok (), out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold rootWrites at h
  cases w with
  | TwoRootPrefix pfx =>
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
    obtain ⟨s, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨i, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    exact write30_ok_preserves _ _ _ _ _ _ h hInit
  | AppendOne append =>
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
    obtain ⟨s, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨r, mid, hW1, h⟩ := bind_trace30_inv _ _ _ _ _ h
    cases r with
    | Err err =>
      obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
      cases Result.ok_injective hBad
    | Ok u =>
      cases u
      have hMid := write30_ok_preserves _ _ _ _ _ _ hW1 hInit
      obtain ⟨s1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      exact write30_ok_preserves _ _ _ _ _ _ h hMid
  | OneRootPrefix pfx =>
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
    obtain ⟨s, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨i, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    exact write30_ok_preserves _ _ _ _ _ _ h hInit

private theorem terminalWrites_writeOk {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (marker_image : Array U8 208#usize) (created : Option Usize)
    (init out : List (Entry R))
    (h : terminalWrites accounts layout lane verified marker_image created init = .ok (.Ok (), out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold terminalWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨ai, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨pvpftrv, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨⟨page_index, page_write, page_error⟩, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨ai1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨ai2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err =>
    obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
    cases Result.ok_injective hBad
  | Ok len =>
    obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r1 with
    | Err err =>
      obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
      cases Result.ok_injective hBad
    | Ok len1 =>
      obtain ⟨r2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases r2 with
      | Err err =>
        obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
        cases Result.ok_injective hBad
      | Ok len2 =>
        obtain ⟨s, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨i1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨b, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨pe, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
          cases Result.ok_injective hBad
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨b1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨pe, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
            cases Result.ok_injective hBad
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨s1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨b2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            cases b2 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨pe, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
              cases Result.ok_injective hBad
            | true =>
              simp only [↓reduceIte] at h
              obtain ⟨s2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨r3, mid1, hW3, h⟩ := bind_trace30_inv _ _ _ _ _ h
              cases r3 with
              | Err err =>
                obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
                cases Result.ok_injective hBad
              | Ok u3 =>
                cases u3
                have hMid1 := write30_ok_preserves _ _ _ _ _ _ hW3 hInit
                obtain ⟨r4, mid2, hW4, h⟩ := bind_trace30_inv _ _ _ _ _ h
                cases r4 with
                | Err err =>
                  obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
                  cases Result.ok_injective hBad
                | Ok u4 =>
                  cases u4
                  have hMid2 := rootWrites_writeOk _ _ _ _ hW4 hMid1
                  obtain ⟨s3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  exact write30_ok_preserves _ _ _ _ _ _ h hMid2

private theorem initializeWrites_writeOk {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1)
    (master_image : Array U8 384#usize)
    (lane_images : Slice (Array U8 768#usize))
    (init out : List (Entry R))
    (h : initializeWrites accounts created master_image lane_images init = .ok (.Ok (), out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold initializeWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err =>
    obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
    cases Result.ok_injective hBad
  | Ok b =>
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pe, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
      cases Result.ok_injective hBad
    | true =>
      simp only [↓reduceIte] at h
      -- Write 1: master
      obtain ⟨ai, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨s, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨r1, m1, hW1, h⟩ := bind_trace30_inv _ _ _ _ _ h
      cases r1 with
      | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
      | Ok u =>
        cases u; have hM1 := write30_ok_preserves _ _ _ _ _ _ hW1 hInit
        -- Write 2: lane 0
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨r2, m2, hW2, h⟩ := bind_trace30_inv _ _ _ _ _ h
        cases r2 with
        | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
        | Ok u =>
          cases u; have hM2 := write30_ok_preserves _ _ _ _ _ _ hW2 hM1
          -- Write 3: lane 1
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨r3, m3, hW3, h⟩ := bind_trace30_inv _ _ _ _ _ h
          cases r3 with
          | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
          | Ok u =>
            cases u; have hM3 := write30_ok_preserves _ _ _ _ _ _ hW3 hM2
            -- Write 4: lane 2
            obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨r4, m4, hW4, h⟩ := bind_trace30_inv _ _ _ _ _ h
            cases r4 with
            | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
            | Ok u =>
              cases u; have hM4 := write30_ok_preserves _ _ _ _ _ _ hW4 hM3
              -- Write 5: lane 3
              obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨r5, m5, hW5, h⟩ := bind_trace30_inv _ _ _ _ _ h
              cases r5 with
              | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
              | Ok u =>
                cases u; have hM5 := write30_ok_preserves _ _ _ _ _ _ hW5 hM4
                -- Write 6: lane 4
                obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                obtain ⟨r6, m6, hW6, h⟩ := bind_trace30_inv _ _ _ _ _ h
                cases r6 with
                | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
                | Ok u =>
                  cases u; have hM6 := write30_ok_preserves _ _ _ _ _ _ hW6 hM5
                  -- Write 7: lane 5
                  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  obtain ⟨r7, m7, hW7, h⟩ := bind_trace30_inv _ _ _ _ _ h
                  cases r7 with
                  | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
                  | Ok u =>
                    cases u; have hM7 := write30_ok_preserves _ _ _ _ _ _ hW7 hM6
                    -- Write 8: lane 6
                    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                    obtain ⟨r8, m8, hW8, h⟩ := bind_trace30_inv _ _ _ _ _ h
                    cases r8 with
                    | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
                    | Ok u =>
                      cases u; have hM8 := write30_ok_preserves _ _ _ _ _ _ hW8 hM7
                      -- Write 9: lane 7
                      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                      obtain ⟨r9, m9, hW9, h⟩ := bind_trace30_inv _ _ _ _ _ h
                      cases r9 with
                      | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
                      | Ok u =>
                        cases u
                        obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
                        subst hOutEq
                        exact write30_ok_preserves _ _ _ _ _ _ hW9 hM8

private theorem checkpointWrites_writeOk {R : Type}
    (checkpoint master : solana_account_info.AccountInfo)
    (checkpoint_data_len : Usize)
    (checkpoint_image : Array U8 192#usize)
    (next_master_image : Array U8 384#usize)
    (init out : List (Entry R))
    (h : checkpointWrites checkpoint master checkpoint_data_len checkpoint_image next_master_image init =
      .ok (.Ok (), out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold checkpointWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err =>
    have hcfEq : cf = .Break (.Err err) := Result.ok_injective hcf.symm
    subst cf
    obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
    exact absurd hBad (from_residual_ne_ok_i7 _ _ _)
  | Ok val =>
    have hcfEq : cf = .Continue val := Result.ok_injective hcf.symm
    subst cf
    obtain ⟨s, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨b, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pe, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
      cases Result.ok_injective hBad
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨s1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨b1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨pe, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
        cases Result.ok_injective hBad
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨s2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨r1, mid, hW1, h⟩ := bind_trace30_inv _ _ _ _ _ h
        cases r1 with
        | Err err =>
          obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
          cases Result.ok_injective hBad
        | Ok u =>
          cases u
          have hMid := write30_ok_preserves _ _ _ _ _ _ hW1 hInit
          obtain ⟨s3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          exact write30_ok_preserves _ _ _ _ _ _ h hMid

private theorem depositWrites_writeOk {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (writable_page_index : Usize) (created_page_data_len : Option Usize)
    (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1)
    (init out : List (Entry R))
    (h : depositWrites accounts writable_page_index created_page_data_len mode inputs init =
      .ok (.Ok (), out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold depositWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨ai, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨⟨page_index, page_write, page_error⟩, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨ai1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err =>
    obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
    cases Result.ok_injective hBad
  | Ok len =>
    obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r1 with
    | Err err =>
      obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
      cases Result.ok_injective hBad
    | Ok len1 =>
      obtain ⟨s, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨i1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨b, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨pe, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
        cases Result.ok_injective hBad
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨b1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨pe, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
          cases Result.ok_injective hBad
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨s1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨r2, mid, hW2, h⟩ := bind_trace30_inv _ _ _ _ _ h
          cases r2 with
          | Err err =>
            obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
            cases Result.ok_injective hBad
          | Ok u =>
            cases u
            have hMid := write30_ok_preserves _ _ _ _ _ _ hW2 hInit
            exact rootWrites_writeOk _ _ _ _ h hMid

private theorem from_residual_pair_ne_ok {R E F : Type}
    (inst : core.convert.From F E) (err : E) (rt s : R) (init out : List (Entry R)) :
    StateT.bind
      (plain (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit inst (core.result.Result.Err err)))
      (fun r => plain (ok (r, rt))) init ≠ .ok ((.Ok (), s), out) := by
  intro h
  obtain ⟨r, hr, hOk⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨hPair, _⟩ := plain30_ok_inv _ _ _ _ hOk
  have hrOk : r = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
  subst hrOk
  exact from_residual_ne_ok_i7 inst err () hr

private theorem nativeInitializeTrace_writeOk {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (initialization : state.PoolInitializationV1)
    (rent : solana_rent.Rent) (rt s : R) (init out : List (Entry R))
    (h : nativeInitializeTrace inst program_id accounts initialization rent rt init =
      .ok ((.Ok (), s), out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold nativeInitializeTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err =>
    have : cf = .Break (.Err err) := Result.ok_injective hcf.symm; subst cf
    exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
  | Ok u =>
    have : cf = .Continue u := Result.ok_injective hcf.symm; subst cf
    obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r1 with
    | Err err =>
      have : cf1 = .Break (.Err err) := Result.ok_injective hcf1.symm; subst cf1
      exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
    | Ok u1 =>
      have : cf1 = .Continue u1 := Result.ok_injective hcf1.symm; subst cf1
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨r2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨cf2, hcf2, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases r2 with
      | Err err =>
        have : cf2 = .Break (.Err err) := Result.ok_injective hcf2.symm; subst cf2
        exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
      | Ok u2 =>
        have : cf2 = .Continue u2 := Result.ok_injective hcf2.symm; subst cf2
        obtain ⟨r3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases r3 with
        | Err err =>
          obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
          cases congrArg Prod.fst (Result.ok_injective hBad)
        | Ok plan =>
          obtain ⟨r4, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases r4 with
          | Err err =>
            obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
            cases congrArg Prod.fst (Result.ok_injective hBad)
          | Ok image =>
            obtain ⟨r5, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            cases r5 with
            | Err err =>
              obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
              cases congrArg Prod.fst (Result.ok_injective hBad)
            | Ok images =>
              obtain ⟨⟨r6, rt1⟩, mid, hCreate, h⟩ := bind_trace30_inv _ _ _ _ _ h
              have hMid : ∀ e ∈ mid, WriteOk30 e :=
                collect_preserves_writeOk _ Entry.pool (fun _ => trivial) init mid _ hCreate hInit
              cases r6 with
              | Err err =>
                obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
                cases congrArg Prod.fst (Result.ok_injective hBad)
              | Ok created =>
                obtain ⟨r7, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                cases r7 with
                | Err err =>
                  obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
                  cases congrArg Prod.fst (Result.ok_injective hBad)
                | Ok u7 =>
                  obtain ⟨r8, mid2, hW, h⟩ := bind_trace30_inv _ _ _ _ _ h
                  obtain ⟨hPair, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
                  have hr8 : r8 = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
                  subst hr8; subst hOutEq
                  exact initializeWrites_writeOk _ _ _ _ _ _ hW hMid

private theorem initializeTrace_writeOk {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (rent : solana_rent.Rent) (rt s : R) (init out : List (Entry R))
    (h : initializeTrace inst program_id accounts instruction_data rent rt init =
      .ok ((.Ok (), s), out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold initializeTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨b, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨cf, hcf, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r with
    | Err err =>
      have : cf = .Break (.Err err) := Result.ok_injective hcf.symm; subst cf
      exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
    | Ok val =>
      have : cf = .Continue val := Result.ok_injective hcf.symm; subst cf
      exact nativeInitializeTrace_writeOk inst program_id accounts val rent rt s init out h hInit
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨cf, hcf, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r with
    | Err err =>
      have : cf = .Break (.Err err) := Result.ok_injective hcf.symm; subst cf
      exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
    | Ok u =>
      have : cf = .Continue u := Result.ok_injective hcf.symm; subst cf
      obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨cf1, hcf1, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases r1 with
      | Err err =>
        have : cf1 = .Break (.Err err) := Result.ok_injective hcf1.symm; subst cf1
        exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
      | Ok u1 =>
        have : cf1 = .Continue u1 := Result.ok_injective hcf1.symm; subst cf1
        obtain ⟨r2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨cf2, hcf2, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases r2 with
        | Err err =>
          have : cf2 = .Break (.Err err) := Result.ok_injective hcf2.symm; subst cf2
          exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
        | Ok val =>
          have : cf2 = .Continue val := Result.ok_injective hcf2.symm; subst cf2
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨r3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨cf3, hcf3, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases r3 with
          | Err err =>
            have : cf3 = .Break (.Err err) := Result.ok_injective hcf3.symm; subst cf3
            exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
          | Ok u3 =>
            have : cf3 = .Continue u3 := Result.ok_injective hcf3.symm; subst cf3
            obtain ⟨r4, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨cf4, hcf4, h⟩ := bind_plain30_inv _ _ _ _ _ h
            cases r4 with
            | Err err =>
              have : cf4 = .Break (.Err err) := Result.ok_injective hcf4.symm; subst cf4
              exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
            | Ok u4 =>
              have : cf4 = .Continue u4 := Result.ok_injective hcf4.symm; subst cf4
              obtain ⟨r5, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨cf5, hcf5, h⟩ := bind_plain30_inv _ _ _ _ _ h
              cases r5 with
              | Err err =>
                have : cf5 = .Break (.Err err) := Result.ok_injective hcf5.symm; subst cf5
                exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
              | Ok u5 =>
                have : cf5 = .Continue u5 := Result.ok_injective hcf5.symm; subst cf5
                obtain ⟨r6, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                cases r6 with
                | Err err =>
                  obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
                  cases congrArg Prod.fst (Result.ok_injective hBad)
                | Ok plan =>
                  obtain ⟨r7, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  cases r7 with
                  | Err err =>
                    obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
                    cases congrArg Prod.fst (Result.ok_injective hBad)
                  | Ok image =>
                    obtain ⟨r8, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                    cases r8 with
                    | Err err =>
                      obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
                      cases congrArg Prod.fst (Result.ok_injective hBad)
                    | Ok images =>
                      obtain ⟨⟨r9, rt1⟩, mid, hCreate, h⟩ := bind_trace30_inv _ _ _ _ _ h
                      have hMid : ∀ e ∈ mid, WriteOk30 e :=
                        collect_preserves_writeOk _ Entry.pool (fun _ => trivial) init mid _ hCreate hInit
                      cases r9 with
                      | Err err =>
                        obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
                        cases congrArg Prod.fst (Result.ok_injective hBad)
                      | Ok created =>
                        obtain ⟨r10, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                        cases r10 with
                        | Err err =>
                          obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
                          cases congrArg Prod.fst (Result.ok_injective hBad)
                        | Ok u10 =>
                          obtain ⟨r11, mid2, hW, h⟩ := bind_trace30_inv _ _ _ _ _ h
                          obtain ⟨hPair, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
                          have hr11 : r11 = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
                          subst hr11; subst hOutEq
                          exact initializeWrites_writeOk _ _ _ _ _ _ hW hMid

private theorem checkpointTrace_writeOk {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (rent : solana_rent.Rent) (rt s : R) (init out : List (Entry R))
    (h : checkpointTrace inst program_id accounts instruction_data rent rt init =
      .ok ((.Ok (), s), out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold checkpointTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err =>
    have : cf = .Break (.Err err) := Result.ok_injective hcf.symm; subst cf
    exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
  | Ok u =>
    have : cf = .Continue u := Result.ok_injective hcf.symm; subst cf
    obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r1 with
    | Err err =>
      have : cf1 = .Break (.Err err) := Result.ok_injective hcf1.symm; subst cf1
      exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
    | Ok u1 =>
      have : cf1 = .Continue u1 := Result.ok_injective hcf1.symm; subst cf1
      obtain ⟨r2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨cf2, hcf2, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases r2 with
      | Err err =>
        have : cf2 = .Break (.Err err) := Result.ok_injective hcf2.symm; subst cf2
        exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
      | Ok u2 =>
        have : cf2 = .Continue u2 := Result.ok_injective hcf2.symm; subst cf2
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨r3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨cf3, hcf3, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases r3 with
        | Err err =>
          have : cf3 = .Break (.Err err) := Result.ok_injective hcf3.symm; subst cf3
          exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
        | Ok u3 =>
          have : cf3 = .Continue u3 := Result.ok_injective hcf3.symm; subst cf3
          obtain ⟨r4, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨cf4, hcf4, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases r4 with
          | Err err =>
            have : cf4 = .Break (.Err err) := Result.ok_injective hcf4.symm; subst cf4
            exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
          | Ok val =>
            have : cf4 = .Continue val := Result.ok_injective hcf4.symm; subst cf4
            obtain ⟨r5, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨cf5, hcf5, h⟩ := bind_plain30_inv _ _ _ _ _ h
            cases r5 with
            | Err err =>
              have : cf5 = .Break (.Err err) := Result.ok_injective hcf5.symm; subst cf5
              exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
            | Ok val1 =>
              have : cf5 = .Continue val1 := Result.ok_injective hcf5.symm; subst cf5
              obtain ⟨⟨r6, rt1⟩, mid, hCreate, h⟩ := bind_trace30_inv _ _ _ _ _ h
              have hMid : ∀ e ∈ mid, WriteOk30 e :=
                collect_preserves_writeOk _ Entry.pool (fun _ => trivial) init mid _ hCreate hInit
              cases r6 with
              | Err err =>
                obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
                cases congrArg Prod.fst (Result.ok_injective hBad)
              | Ok created =>
                obtain ⟨r7, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                cases r7 with
                | Err err =>
                  obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
                  cases congrArg Prod.fst (Result.ok_injective hBad)
                | Ok len =>
                  obtain ⟨r8, mid2, hW, h⟩ := bind_trace30_inv _ _ _ _ _ h
                  obtain ⟨hPair, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
                  have hr8 : r8 = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
                  subst hr8; subst hOutEq
                  exact checkpointWrites_writeOk _ _ _ _ _ _ _ hW hMid

private theorem depositTrace_writeOk {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (rent : solana_rent.Rent) (rt s : R) (init out : List (Entry R))
    (h : depositTrace inst program_id accounts instruction_data rent rt init =
      .ok ((.Ok (), s), out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold depositTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err =>
    obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
    cases congrArg Prod.fst (Result.ok_injective hBad)
  | Ok inputs =>
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r1 with
    | Err err =>
      obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
      cases congrArg Prod.fst (Result.ok_injective hBad)
    | Ok selected =>
      rcases selected with ⟨mode, token_start, expected_accounts⟩
      obtain ⟨r2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases r2 with
      | Err err =>
        obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
        cases congrArg Prod.fst (Result.ok_injective hBad)
      | Ok plan =>
        obtain ⟨⟨r3, rt1⟩, mid1, hPrep, h⟩ := bind_trace30_inv _ _ _ _ _ h
        have hMid1 : ∀ e ∈ mid1, WriteOk30 e :=
          collect_preserves_writeOk _ Entry.pool (fun _ => trivial) init mid1 _ hPrep hInit
        cases r3 with
        | Err err =>
          obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
          cases congrArg Prod.fst (Result.ok_injective hBad)
        | Ok prepared =>
          rcases prepared with ⟨writable_page_index, created_page_data_len, updated_native⟩
          obtain ⟨r4, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases r4 with
          | Err err =>
            obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
            cases congrArg Prod.fst (Result.ok_injective hBad)
          | Ok plan1 =>
            obtain ⟨⟨r5, rt2⟩, mid2, hSettle, h⟩ := bind_trace30_inv _ _ _ _ _ h
            have hMid2 : ∀ e ∈ mid2, WriteOk30 e :=
              collect_preserves_writeOk _ Entry.pool (fun _ => trivial) mid1 mid2 _ hSettle hMid1
            cases r5 with
            | Err err =>
              obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
              cases congrArg Prod.fst (Result.ok_injective hBad)
            | Ok u5 =>
              obtain ⟨r6, mid3, hW, h⟩ := bind_trace30_inv _ _ _ _ _ h
              obtain ⟨hPair, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
              have hr6 : r6 = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
              subst hr6; subst hOutEq
              exact depositWrites_writeOk _ _ _ _ _ _ _ hW hMid2

private theorem dispatchTrace_writeOk {R : Type}
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (current_slot : U64)
    (init out : List (Entry R))
    (ans : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError)
    (h : dispatchTrace pool_program master checkpoint lane policy registry_accounts
      verifier_program proof verifier_checkpoint request current_slot init = .ok (ans, out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold dispatchTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨cf, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases cf with
  | Break residual =>
    obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
    subst hOutEq
    exact hInit
  | Continue val =>
    obtain ⟨⟨r1, _⟩, mid, hV, h⟩ := bind_trace30_inv _ _ _ _ _ h
    obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
    subst hOutEq
    exact collect_preserves_writeOk _ Entry.verifier (fun _ => trivial) init out _ hV hInit

private theorem hostVerify_writeOk {R : Type}
    (self : pair_forest.SolanaPairForestTerminalHostV1)
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (current_slot : U64)
    (init out : List (Entry R))
    (res : core.result.Result pair_forest_dispatch.AuthenticatedPairForestResultV1
      solana_program_error.ProgramError × pair_forest.SolanaPairForestTerminalHostV1)
    (h : hostVerify self pool_program master checkpoint lane policy registry_accounts
      verifier_program proof verifier_checkpoint request current_slot init = .ok (res, out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold hostVerify at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, mid, hD, h⟩ := bind_trace30_inv _ _ _ _ _ h
  obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
  subst hOutEq
  exact dispatchTrace_writeOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD hInit

private theorem verifyTrace_writeOk {R : Type}
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (current_slot : U64)
    (host : Unit) (init out : List (Entry R))
    (res : core.result.Result pair_forest.TerminalVerifiedV1
      solana_program_error.ProgramError × Unit)
    (h : verifyTrace program_id accounts inputs layout current_slot host init = .ok (res, out))
    (hInit : ∀ e ∈ init, WriteOk30 e) :
    ∀ e ∈ out, WriteOk30 e := by
  unfold verifyTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases hIdx : layout.verifier_checkpoint_index with
  | none =>
    simp only [hIdx] at h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨⟨r, host1⟩, mid, hHV, h⟩ := bind_trace30_inv _ _ _ _ _ h
    have hMid := hostVerify_writeOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hHV hInit
    obtain ⟨cf, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases cf with
    | Break _ =>
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h; subst hOutEq; exact hMid
    | Continue _ =>
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨cf1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases cf1 with
      | Break _ =>
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h; subst hOutEq; exact hMid
      | Continue _ =>
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨cf2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases cf2 with
        | Break _ =>
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h; subst hOutEq; exact hMid
        | Continue _ =>
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨cf3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases cf3 with
          | Break _ =>
            obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h; subst hOutEq; exact hMid
          | Continue _ =>
            obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h; subst hOutEq; exact hMid
  | some index =>
    simp only [hIdx] at h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨⟨r, host1⟩, mid, hHV, h⟩ := bind_trace30_inv _ _ _ _ _ h
    have hMid := hostVerify_writeOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hHV hInit
    obtain ⟨cf, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases cf with
    | Break _ =>
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h; subst hOutEq; exact hMid
    | Continue _ =>
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨cf1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases cf1 with
      | Break _ =>
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h; subst hOutEq; exact hMid
      | Continue _ =>
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨cf2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases cf2 with
        | Break _ =>
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h; subst hOutEq; exact hMid
        | Continue _ =>
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨cf3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases cf3 with
          | Break _ =>
            obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h; subst hOutEq; exact hMid
          | Continue _ =>
            obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h; subst hOutEq; exact hMid

private theorem liftTrace30_preserves_ok32 {R A : Type}
    (t : Trace R A) (init out : List (Entry32 R)) (a : A)
    (h : liftTrace30 t init = .ok (a, out))
    (hInit : ∀ e ∈ init, WriteAndTransferOk32 e)
    (hBody : ∀ log30, t [] = .ok (a, log30) → ∀ e ∈ log30, WriteOk30 e) :
    ∀ e ∈ out, WriteAndTransferOk32 e := by
  obtain ⟨log30, ht, rfl⟩ := liftTrace30_inv t init out a h
  intro e he
  rcases List.mem_append.mp he with he1 | he2
  · exact hInit e he1
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he2
    exact liftEntry30_writeOk e0 (hBody log30 ht e0 he0)

private theorem run32_writeAndTransferOk {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (log : List (Entry32 R))
    (h : run32 inst program accounts data slot rent r [] = .ok ((.Ok (), s), log)) :
    ∀ e ∈ log, WriteAndTransferOk32 e := by
  obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, r2, verified, host1, master,
    image, l1, l2, l3, l4, _, hPrep, hVer, _, hSet, hFee, _, hW⟩ :=
    run32_stages inst program accounts data slot rent r s log h
  have h0 : ∀ e ∈ ([] : List (Entry32 R)), WriteAndTransferOk32 e := by
    intro e he; cases he
  have h1 : ∀ e ∈ l1, WriteAndTransferOk32 e :=
    liftTrace30_preserves_ok32 _ [] l1 _ hPrep h0 fun log30 ht =>
      collect_preserves_writeOk _ Entry.pool (fun _ => trivial) [] log30 _ ht (fun _ h => by cases h)
  have h2 : ∀ e ∈ l2, WriteAndTransferOk32 e :=
    liftTrace30_preserves_ok32 _ l1 l2 _ hVer h1 fun log30 ht =>
      verifyTrace_writeOk _ _ _ _ _ _ [] log30 _ ht (fun _ h => by cases h)
  have h3 : ∀ e ∈ l3, WriteAndTransferOk32 e := by
    cases plan with
    | none =>
      obtain ⟨_, rfl⟩ := settleTrace32_none_inv inst r1 r2 accounts master layout.token_start l2 l3 hSet
      exact h2
    | some twpv =>
      cases twpv with
      | Spl p =>
        exact liftTrace30_preserves_ok32 _ l2 l3 _ hSet h2 fun log30 ht =>
          collect_preserves_writeOk _ Entry.pool (fun _ => trivial) [] log30 _ ht (fun _ h => by cases h)
      | Native p =>
        obtain ⟨_, va, da, _, _, hTr, rfl⟩ :=
          settleTrace32_native_inv inst r1 r2 accounts master layout.token_start p l2 l3 hSet
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · exact h2 e he1
        · simp only [List.mem_singleton] at he2
          subst he2
          exact ⟨rfl, hTr⟩
  have h4 : ∀ e ∈ l4, WriteAndTransferOk32 e := by
    cases feePlan with
    | none =>
      rw [← hFee.2]; exact h3
    | some fp =>
      cases fp with
      | Spl p =>
        exact liftTrace30_preserves_ok32 _ l3 l4 _ hFee h3 fun log30 ht =>
          collect_preserves_writeOk _ Entry.pool (fun _ => trivial) [] log30 _ ht (fun _ h => by cases h)
      | Native np =>
        obtain ⟨_, va, pa, _, _, hTr, rfl⟩ :=
          feeTrace32_native_inv inst r2 s accounts master layout.token_start inputs.withdrawal np l3 l4 hFee
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · exact h3 e he1
        · simp only [List.mem_singleton] at he2
          subst he2
          exact ⟨rfl, hTr⟩
  exact liftTrace30_preserves_ok32 _ l4 log _ hW h4 fun log30 ht =>
    terminalWrites_writeOk _ _ _ _ _ _ [] log30 ht (fun _ h => by cases h)

/-- **Condition 1 lemma (adoption of `RuntimeFaithfulPool33`, 9 Dec 2026)**:
On any successful per-invocation Pool run (`processTraceAt7 env program accounts data [] =
.ok (.Ok (), log)`), every logged `.WRITE` entry and every logged `.TRANSFER_LAMPORTS`
entry has recorded answer `.Ok ()` AND its underlying `account_write.write_account_data_v1`
or `account_write.transfer_lamports_v1` call returned `.ok (.Ok ())`.
Hence `Faithful32.effect32` never applies a data write or lamport transfer that did not
succeed. -/
theorem processTraceAt7_logged_writes_and_transfers_ok (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : processTraceAt7 env program accounts data [] = .ok (.Ok (), log)) :
    (∀ account start stop bytes answer,
      Entry32.WRITE account start stop bytes answer ∈ log →
      answer = .Ok () ∧
      account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) ∧
    (∀ fromAcc toAcc amount answer,
      Entry32.TRANSFER_LAMPORTS fromAcc toAcc amount answer ∈ log →
      answer = .Ok () ∧
      account_write.transfer_lamports_v1 fromAcc toAcc amount = .ok (.Ok ())) := by
  have hAll : ∀ e ∈ log, WriteAndTransferOk32 e := by
    cases processTraceAt7_cases env program accounts data log h with
    | init rent log30 _ hInit hLogEq _ =>
      subst hLogEq
      have h30 := initializeTrace_writeOk solana program accounts data rent () () [] log30 hInit
        (fun _ he => by cases he)
      intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact liftEntry30_writeOk e0 (h30 e0 he0)
    | checkpoint rent log30 _ hChk hLogEq _ =>
      subst hLogEq
      have h30 := checkpointTrace_writeOk solana program accounts data rent () () [] log30 hChk
        (fun _ he => by cases he)
      intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact liftEntry30_writeOk e0 (h30 e0 he0)
    | deposit rent log30 _ hDep hLogEq _ =>
      subst hLogEq
      have h30 := depositTrace_writeOk solana program accounts data rent () () [] log30 hDep
        (fun _ he => by cases he)
      intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact liftEntry30_writeOk e0 (h30 e0 he0)
    | terminal clock rent _ _ hRun _ =>
      exact run32_writeAndTransferOk solana program accounts data clock.slot rent () () log hRun
  exact ⟨fun account start stop bytes answer hMem => hAll _ hMem,
    fun fromAcc toAcc amount answer hMem => hAll _ hMem⟩

/-- Frozen-environment specialization of `processTraceAt7_logged_writes_and_transfers_ok`
for `processTrace32`. -/
theorem processTrace32_logged_writes_and_transfers_ok
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : processTrace32 program accounts data [] = .ok (.Ok (), log)) :
    (∀ account start stop bytes answer,
      Entry32.WRITE account start stop bytes answer ∈ log →
      answer = .Ok () ∧
      account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) ∧
    (∀ fromAcc toAcc amount answer,
      Entry32.TRANSFER_LAMPORTS fromAcc toAcc amount answer ∈ log →
      answer = .Ok () ∧
      account_write.transfer_lamports_v1 fromAcc toAcc amount = .ok (.Ok ())) :=
  processTraceAt7_logged_writes_and_transfers_ok frozenSyscalls7 program accounts data log h

#print axioms dispatchAt7_frozen
#print axioms processAt7_frozen
#print axioms dispatchTraceAt7_simulation
#print axioms processTraceAt7_simulation
#print axioms RuntimeFaithfulPool33_frozen
#print axioms RuntimePoolNestedOutcome15At7_frozen
#print axioms pool_satisfier33
#print axioms dispatchTraceAt7_cases
#print axioms processTraceAt7_cases
#print axioms processAt7_dispatch_faithful
#print axioms processAt7_stackHeight_eq_top
#print axioms nested_not_success7
#print axioms nested_no_success_log7
#print axioms nested_outcome_satisfier7
#print axioms nested_outcome_violator7
#print axioms nested_effective_identity7
#print axioms processTraceAt7_logged_writes_and_transfers_ok
#print axioms processTrace32_logged_writes_and_transfers_ok

end AspisRefine.Pool.InvocationEnv7
end
