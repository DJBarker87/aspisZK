import AspisStateWriteLogs5

/-! Status: target not yet established. Computed source logs, not a physical endpoint assertion. -/
namespace AspisRefine.State.Log5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
noncomputable section
open Aeneas.Std.Result

def create_initialize_accounts_v1Trace
  {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (plan : pair_forest.InitializePlanV1) (runtime : R) :
  Trace R ((core.result.Result pair_forest.InitializeCreatedV1
    solana_program_error.ProgramError) × R)
  :=
  collect (pair_forest.create_initialize_accounts_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts plan (runtime,[])) Entry.pool

theorem create_initialize_accounts_v1Trace_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (plan : pair_forest.InitializePlanV1)
  (runtime : R) (log : List (Entry R)) :
  Projects Prod.fst (create_initialize_accounts_v1Trace processorPoolCpiRuntimeV1Inst program_id accounts plan runtime log)
    (pair_forest.create_initialize_accounts_v1 processorPoolCpiRuntimeV1Inst program_id accounts plan runtime) := by
  apply collect_projects
  exact pair_forest_create_initialize_accounts_v1_simulation _ _ _ _ _ _

def create_checkpoint_account_if_needed_v1Trace
  {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
  (preparation : processor.FreshPdaPreparationV1) (runtime : R) :
  Trace R ((core.result.Result (Option account_write.AccountCopyV1)
    solana_program_error.ProgramError) × R)
  :=
  collect (pair_forest.create_checkpoint_account_if_needed_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts planned preparation (runtime,[])) Entry.pool

theorem create_checkpoint_account_if_needed_v1Trace_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
  (preparation : processor.FreshPdaPreparationV1)
  (runtime : R) (log : List (Entry R)) :
  Projects Prod.fst (create_checkpoint_account_if_needed_v1Trace processorPoolCpiRuntimeV1Inst program_id accounts planned preparation runtime log)
    (pair_forest.create_checkpoint_account_if_needed_v1 processorPoolCpiRuntimeV1Inst program_id accounts planned preparation runtime) := by
  apply collect_projects
  exact pair_forest_create_checkpoint_account_if_needed_v1_simulation _ _ _ _ _ _ _

def prepare_deposit_writable_page_v1Trace
  {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (lane_account : solana_account_info.AccountInfo)
  (current_page : solana_account_info.AccountInfo)
  (mode : pair_forest.PairForestDepositPageModeV1) (is_native : Bool)
  (token_start : Std.Usize) (rent : solana_rent.Rent)
  (runtime : R) :
  Trace R ((core.result.Result (Std.Usize × (Option Std.Usize) × (Option Std.U64))
    solana_program_error.ProgramError) × R)
  :=
  collect (pair_forest.prepare_deposit_writable_page_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts lane_account current_page mode is_native token_start rent (runtime,[])) Entry.pool

theorem prepare_deposit_writable_page_v1Trace_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (lane_account : solana_account_info.AccountInfo)
  (current_page : solana_account_info.AccountInfo)
  (mode : pair_forest.PairForestDepositPageModeV1)
  (is_native : Bool)
  (token_start : Std.Usize)
  (rent : solana_rent.Rent)
  (runtime : R) (log : List (Entry R)) :
  Projects Prod.fst (prepare_deposit_writable_page_v1Trace processorPoolCpiRuntimeV1Inst program_id accounts lane_account current_page mode is_native token_start rent runtime log)
    (pair_forest.prepare_deposit_writable_page_v1 processorPoolCpiRuntimeV1Inst program_id accounts lane_account current_page mode is_native token_start rent runtime) := by
  apply collect_projects
  exact pair_forest_prepare_deposit_writable_page_v1_simulation _ _ _ _ _ _ _ _ _ _ _

def settle_deposit_transfer_v1Trace
  {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (runtime : R) (accounts : Slice solana_account_info.AccountInfo)
  (token_start : Std.Usize) (transfer_plan : pair_forest.DepositTransferPlanV1)
  :
  Trace R ((core.result.Result Unit solana_program_error.ProgramError) × R)
  :=
  collect (pair_forest.settle_deposit_transfer_v1 (logged processorPoolCpiRuntimeV1Inst) program_id (runtime,[]) accounts token_start transfer_plan) Entry.pool

theorem settle_deposit_transfer_v1Trace_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (runtime : R)
  (accounts : Slice solana_account_info.AccountInfo)
  (token_start : Std.Usize)
  (transfer_plan : pair_forest.DepositTransferPlanV1) (log : List (Entry R)) :
  Projects Prod.fst (settle_deposit_transfer_v1Trace processorPoolCpiRuntimeV1Inst program_id runtime accounts token_start transfer_plan log)
    (pair_forest.settle_deposit_transfer_v1 processorPoolCpiRuntimeV1Inst program_id runtime accounts token_start transfer_plan) := by
  apply collect_projects
  exact pair_forest_settle_deposit_transfer_v1_simulation _ _ _ _ _ _ _

def create_native_initialize_accounts_v1Trace
  {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (plan : pair_forest.InitializePlanV1) (rent : solana_rent.Rent) (runtime : R) :
  Trace R ((core.result.Result pair_forest.InitializeCreatedV1
    solana_program_error.ProgramError) × R)
  :=
  collect (pair_forest.create_native_initialize_accounts_v1 (logged processorPoolCpiRuntimeV1Inst) program_id accounts plan rent (runtime,[])) Entry.pool

theorem create_native_initialize_accounts_v1Trace_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (plan : pair_forest.InitializePlanV1)
  (rent : solana_rent.Rent)
  (runtime : R) (log : List (Entry R)) :
  Projects Prod.fst (create_native_initialize_accounts_v1Trace processorPoolCpiRuntimeV1Inst program_id accounts plan rent runtime log)
    (pair_forest.create_native_initialize_accounts_v1 processorPoolCpiRuntimeV1Inst program_id accounts plan rent runtime) := by
  apply collect_projects
  exact pair_forest_create_native_initialize_accounts_v1_simulation _ _ _ _ _ _ _

def nativeInitializeTrace
  {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (initialization : state.PoolInitializationV1) (rent : solana_rent.Rent)
  (runtime : R) :
  Trace R ((core.result.Result Unit solana_program_error.ProgramError) × R)
  := do
  let r ←
    pair_forest.require_exact_account_count accounts
      pair_forest.POOL_V1_PAIR_FOREST_NATIVE_INITIALIZE_ACCOUNT_COUNT
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← processor.require_unique_accounts accounts
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let ai ←
        Slice.index_usize accounts
          pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX
      let ai1 ←
        Slice.index_usize accounts
          pair_forest.FOREST_NATIVE_INIT_SYSTEM_ACCOUNT_INDEX
      let r2 ← processor.require_payer_and_system_program ai ai1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r3 ←
          pair_forest.plan_native_initialize_accounts_v1 program_id accounts
            rent
        match r3 with
        | core.result.Result.Ok plan =>
          let r4 ←
            pair_forest.forest_master_image_box_v1 plan.expected_master
              initialization plan.master_bump
          match r4 with
          | core.result.Result.Ok image =>
            let r5 ←
              pair_forest.genesis_lane_images_v1 plan.expected_master
                plan.lane_bumps
            match r5 with
            | core.result.Result.Ok images =>
              let (r6, runtime1) ←
                create_native_initialize_accounts_v1Trace
                  processorPoolCpiRuntimeV1Inst program_id accounts plan rent
                  runtime
              match r6 with
              | core.result.Result.Ok created =>
                let r7 ←
                  pair_forest.require_initialize_accounts_zeroed_v1 program_id
                    accounts created rent
                match r7 with
                | core.result.Result.Ok _ =>
                  let s := alloc.vec.Vec.deref images
                  let r8 ←
                    initializeWrites accounts created
                      image s
                  ok (r8, runtime1)
                | core.result.Result.Err _ => ok (r7, runtime1)
              | core.result.Result.Err err =>
                ok (core.result.Result.Err err, runtime1)
            | core.result.Result.Err err =>
              ok (core.result.Result.Err err, runtime)
          | core.result.Result.Err err =>
            ok (core.result.Result.Err err, runtime)
        | core.result.Result.Err err =>
          ok (core.result.Result.Err err, runtime)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (r3, runtime)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (r2, runtime)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame solana_program_error.ProgramError) residual
    ok (r1, runtime)

theorem nativeInitializeTrace_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (initialization : state.PoolInitializationV1)
  (rent : solana_rent.Rent)
  (runtime : R) (log : List (Entry R)) :
  Projects Prod.fst (nativeInitializeTrace processorPoolCpiRuntimeV1Inst program_id accounts initialization rent runtime log)
    (pair_forest.process_pair_forest_native_initialize_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts initialization rent runtime) := by
  unfold nativeInitializeTrace pair_forest.process_pair_forest_native_initialize_with_runtime_v1
  terminal_project
  all_goals first
  | exact initializeWrites_simulation _ _ _ _ _
  | exact create_native_initialize_accounts_v1Trace_simulation _ _ _ _ _ _ _

def initializeTrace
  {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :
  Trace R ((core.result.Result Unit solana_program_error.ProgramError) × R)
  := do
  let b ← pair_forest.is_native_initialize_instruction_v1 instruction_data
  if b
  then
    let r ← pair_forest.decode_forest_initialization_box_v1 instruction_data
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      nativeInitializeTrace
        processorPoolCpiRuntimeV1Inst program_id accounts val rent runtime
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (r1, runtime)
  else
  let r ←
    pair_forest.require_exact_account_count accounts
      pair_forest.POOL_V1_PAIR_FOREST_INITIALIZE_ACCOUNT_COUNT
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← processor.require_unique_accounts accounts
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ←
        pair_forest.decode_forest_initialization_box_v1 instruction_data
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let ai ←
          Slice.index_usize accounts
            pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX
        let ai1 ←
          Slice.index_usize accounts
            pair_forest.FOREST_INIT_TOKEN_PROGRAM_ACCOUNT_INDEX
        let ai2 ←
          Slice.index_usize accounts
            pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX
        let ai3 ←
          Slice.index_usize accounts
            pair_forest.FOREST_INIT_SYSTEM_ACCOUNT_INDEX
        let r3 ← processor.require_payer_and_system_program ai2 ai3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r4 ← processor.require_token_program_account ai1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let r5 ← pair_forest.require_forest_mint_account val ai
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let r6 ←
                pair_forest.plan_initialize_accounts_v1 program_id accounts
              match r6 with
              | core.result.Result.Ok plan =>
                let r7 ←
                  pair_forest.forest_master_image_box_v1 plan.expected_master
                    val plan.master_bump
                match r7 with
                | core.result.Result.Ok image =>
                  let r8 ←
                    pair_forest.genesis_lane_images_v1 plan.expected_master
                      plan.lane_bumps
                  match r8 with
                  | core.result.Result.Ok images =>
                    let (r9, runtime1) ←
                      create_initialize_accounts_v1Trace
                        processorPoolCpiRuntimeV1Inst program_id accounts plan
                        runtime
                    match r9 with
                    | core.result.Result.Ok created =>
                      let r10 ←
                        pair_forest.require_initialize_accounts_zeroed_v1
                          program_id accounts created rent
                      match r10 with
                      | core.result.Result.Ok _ =>
                        let s := alloc.vec.Vec.deref images
                        let r11 ←
                          initializeWrites accounts
                            created image s
                        ok (r11, runtime1)
                      | core.result.Result.Err _ => ok (r10, runtime1)
                    | core.result.Result.Err err =>
                      ok (core.result.Result.Err err, runtime1)
                  | core.result.Result.Err err =>
                    ok (core.result.Result.Err err, runtime)
                | core.result.Result.Err err =>
                  ok (core.result.Result.Err err, runtime)
              | core.result.Result.Err err =>
                ok (core.result.Result.Err err, runtime)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame
                  solana_program_error.ProgramError) residual
              ok (r6, runtime)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame solana_program_error.ProgramError)
                residual
            ok (r5, runtime)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame solana_program_error.ProgramError)
              residual
          ok (r4, runtime)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (r3, runtime)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (r2, runtime)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame solana_program_error.ProgramError) residual
    ok (r1, runtime)

theorem initializeTrace_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8)
  (rent : solana_rent.Rent)
  (runtime : R) (log : List (Entry R)) :
  Projects Prod.fst (initializeTrace processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime log)
    (pair_forest.process_pair_forest_initialize_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime) := by
  unfold initializeTrace pair_forest.process_pair_forest_initialize_with_runtime_v1
  terminal_project
  all_goals first
  | exact nativeInitializeTrace_simulation _ _ _ _ _ _ _
  | exact initializeWrites_simulation _ _ _ _ _
  | exact create_initialize_accounts_v1Trace_simulation _ _ _ _ _ _

#check @initializeTrace_simulation
#print axioms initializeTrace_simulation

def checkpointTrace
  {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :
  Trace R ((core.result.Result Unit solana_program_error.ProgramError) × R)
  := do
  let r ←
    pair_forest.decode_pair_forest_checkpoint_instruction_v1 instruction_data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      pair_forest.require_exact_account_count accounts
        pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_COUNT
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← processor.require_unique_accounts accounts
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let ai ←
          Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX
        let i ←
          lift (Std.Usize.wrapping_add
            pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX
            aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT)
        let lanes ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice
            solana_account_info.AccountInfo) accounts
            {
              start := pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX,
              «end» := i
            }
        let ai1 ←
          Slice.index_usize accounts
            pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX
        let ai2 ←
          Slice.index_usize accounts
            pair_forest.FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX
        let ai3 ←
          Slice.index_usize accounts
            pair_forest.FOREST_CHECKPOINT_SYSTEM_ACCOUNT_INDEX
        let r3 ← processor.require_payer_and_system_program ai2 ai3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r4 ←
            pair_forest.plan_pair_forest_checkpoint_accounts_v1 program_id ai
              lanes ai1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r5 ←
              processor.plan_fresh_program_pda ai1 program_id val.checkpoint
                aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (r6, runtime1) ←
                create_checkpoint_account_if_needed_v1Trace
                  processorPoolCpiRuntimeV1Inst program_id accounts val val1
                  runtime
              match r6 with
              | core.result.Result.Ok created =>
                let r7 ←
                  pair_forest.checkpoint_zeroed_data_len_v1 program_id ai1
                    created rent
                match r7 with
                | core.result.Result.Ok len =>
                  let r8 ←
                    checkpointWrites ai1 ai len
                      val.checkpoint_image val.next_master_image
                  ok (r8, runtime1)
                | core.result.Result.Err err =>
                  ok (core.result.Result.Err err, runtime1)
              | core.result.Result.Err err =>
                ok (core.result.Result.Err err, runtime1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame
                  solana_program_error.ProgramError) residual
              ok (r6, runtime)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame solana_program_error.ProgramError)
                residual
            ok (r5, runtime)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame solana_program_error.ProgramError)
              residual
          ok (r4, runtime)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (r3, runtime)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (r2, runtime)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame solana_program_error.ProgramError) residual
    ok (r1, runtime)

theorem checkpointTrace_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8)
  (rent : solana_rent.Rent)
  (runtime : R) (log : List (Entry R)) :
  Projects Prod.fst (checkpointTrace processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime log)
    (pair_forest.process_pair_forest_checkpoint_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime) := by
  unfold checkpointTrace pair_forest.process_pair_forest_checkpoint_with_runtime_v1
  terminal_project
  all_goals first
  | exact checkpointWrites_simulation _ _ _ _ _ _
  | exact create_checkpoint_account_if_needed_v1Trace_simulation _ _ _ _ _ _ _

#check @checkpointTrace_simulation
#print axioms checkpointTrace_simulation

def depositTrace
  {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) :
  Trace R ((core.result.Result Unit solana_program_error.ProgramError) × R)
  := do
  let r ←
    pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data
  match r with
  | core.result.Result.Ok inputs =>
    let ai ←
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX
    let ai1 ←
      Slice.index_usize accounts
        pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX
    let is_native ← vault.is_native_sol_identity_v1 inputs.master.identity
    let r1 ←
      pair_forest.select_deposit_page_mode_v1 program_id accounts ai ai1
        inputs.lane inputs.append.root_sequence is_native
    match r1 with
    | core.result.Result.Ok selected =>
      let (mode, token_start, expected_accounts) := selected
      let r2 ←
        pair_forest.plan_deposit_transfer_v1 program_id accounts inputs
          token_start expected_accounts is_native rent
      match r2 with
      | core.result.Result.Ok plan =>
        let (r3, runtime1) ←
          prepare_deposit_writable_page_v1Trace
            processorPoolCpiRuntimeV1Inst program_id accounts ai ai1 mode
            is_native token_start rent runtime
        match r3 with
        | core.result.Result.Ok prepared =>
          let (writable_page_index, created_page_data_len,
            updated_native_source_lamports) := prepared
          let r4 ←
            pair_forest.adjust_deposit_transfer_plan_v1 plan
              updated_native_source_lamports
          match r4 with
          | core.result.Result.Ok plan1 =>
            let (r5, runtime2) ←
              settle_deposit_transfer_v1Trace
                processorPoolCpiRuntimeV1Inst program_id runtime1 accounts
                token_start plan1
            match r5 with
            | core.result.Result.Ok _ =>
              let r6 ←
                depositWrites accounts
                  writable_page_index created_page_data_len mode inputs
              ok (r6, runtime2)
            | core.result.Result.Err _ => ok (r5, runtime2)
          | core.result.Result.Err err =>
            ok (core.result.Result.Err err, runtime1)
        | core.result.Result.Err err =>
          ok (core.result.Result.Err err, runtime1)
      | core.result.Result.Err err => ok (core.result.Result.Err err, runtime)
    | core.result.Result.Err err => ok (core.result.Result.Err err, runtime)
  | core.result.Result.Err err => ok (core.result.Result.Err err, runtime)

theorem depositTrace_simulation
  {R : Type _}
  (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (instruction_data : Slice Std.U8)
  (rent : solana_rent.Rent)
  (runtime : R) (log : List (Entry R)) :
  Projects Prod.fst (depositTrace processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime log)
    (pair_forest.process_pair_forest_deposit_with_runtime_v1 processorPoolCpiRuntimeV1Inst program_id accounts instruction_data rent runtime) := by
  unfold depositTrace pair_forest.process_pair_forest_deposit_with_runtime_v1
  terminal_project
  all_goals first
  | exact depositWrites_simulation _ _ _ _ _ _
  | exact prepare_deposit_writable_page_v1Trace_simulation _ _ _ _ _ _ _ _ _ _ _
  | exact settle_deposit_transfer_v1Trace_simulation _ _ _ _ _ _ _

#check @depositTrace_simulation
#print axioms depositTrace_simulation
end
end AspisRefine.State.Log5
