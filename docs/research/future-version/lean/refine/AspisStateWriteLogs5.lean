import AspisStateRuntimeLogs5

/-! Status: target not yet established. Computed source logs, not a physical endpoint assertion. -/
namespace AspisRefine.State.Log5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
noncomputable section
open Aeneas.Std.Result

def initializeWrites {R : Type}
  (accounts : Slice solana_account_info.AccountInfo)
  (created : pair_forest.InitializeCreatedV1)
  (master_image : Array Std.U8 384#usize)
  (lane_images : Slice (Array Std.U8 768#usize)) :
  Trace R (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let r ←
    pair_forest.initialize_writes_fit_v1 accounts created master_image
      lane_images
  match r with
  | core.result.Result.Ok b =>
    if b
    then
      let ai ←
        Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX
      let s ← lift (Array.to_slice master_image)
      let r1 ←
        AspisRefine.Pool.Combined30.write ai 0#usize
          aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
          s
      match r1 with
      | core.result.Result.Ok _ =>
        let i ←
          lift (Std.Usize.wrapping_add
            pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 0#usize)
        let ai1 ← Slice.index_usize accounts i
        let a ← Slice.index_usize lane_images 0#usize
        let s1 ← lift (Array.to_slice a)
        let i1 ←
          aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
        let r2 ← AspisRefine.Pool.Combined30.write ai1 0#usize i1 s1
        match r2 with
        | core.result.Result.Ok _ =>
          let i2 ←
            lift (Std.Usize.wrapping_add
              pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 1#usize)
          let ai2 ← Slice.index_usize accounts i2
          let a1 ← Slice.index_usize lane_images 1#usize
          let s2 ← lift (Array.to_slice a1)
          let r3 ← AspisRefine.Pool.Combined30.write ai2 0#usize i1 s2
          match r3 with
          | core.result.Result.Ok _ =>
            let i3 ←
              lift (Std.Usize.wrapping_add
                pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 2#usize)
            let ai3 ← Slice.index_usize accounts i3
            let a2 ← Slice.index_usize lane_images 2#usize
            let s3 ← lift (Array.to_slice a2)
            let r4 ← AspisRefine.Pool.Combined30.write ai3 0#usize i1 s3
            match r4 with
            | core.result.Result.Ok _ =>
              let i4 ←
                lift (Std.Usize.wrapping_add
                  pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 3#usize)
              let ai4 ← Slice.index_usize accounts i4
              let a3 ← Slice.index_usize lane_images 3#usize
              let s4 ← lift (Array.to_slice a3)
              let r5 ← AspisRefine.Pool.Combined30.write ai4 0#usize i1 s4
              match r5 with
              | core.result.Result.Ok _ =>
                let i5 ←
                  lift (Std.Usize.wrapping_add
                    pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 4#usize)
                let ai5 ← Slice.index_usize accounts i5
                let a4 ← Slice.index_usize lane_images 4#usize
                let s5 ← lift (Array.to_slice a4)
                let r6 ←
                  AspisRefine.Pool.Combined30.write ai5 0#usize i1 s5
                match r6 with
                | core.result.Result.Ok _ =>
                  let i6 ←
                    lift (Std.Usize.wrapping_add
                      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 5#usize)
                  let ai6 ← Slice.index_usize accounts i6
                  let a5 ← Slice.index_usize lane_images 5#usize
                  let s6 ← lift (Array.to_slice a5)
                  let r7 ←
                    AspisRefine.Pool.Combined30.write ai6 0#usize i1 s6
                  match r7 with
                  | core.result.Result.Ok _ =>
                    let i7 ←
                      lift (Std.Usize.wrapping_add
                        pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 6#usize)
                    let ai7 ← Slice.index_usize accounts i7
                    let a6 ← Slice.index_usize lane_images 6#usize
                    let s7 ← lift (Array.to_slice a6)
                    let r8 ←
                      AspisRefine.Pool.Combined30.write ai7 0#usize i1 s7
                    match r8 with
                    | core.result.Result.Ok _ =>
                      let i8 ←
                        lift (Std.Usize.wrapping_add
                          pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 7#usize)
                      let ai8 ← Slice.index_usize accounts i8
                      let a7 ← Slice.index_usize lane_images 7#usize
                      let s8 ← lift (Array.to_slice a7)
                      let r9 ←
                        AspisRefine.Pool.Combined30.write ai8 0#usize i1 s8
                      match r9 with
                      | core.result.Result.Ok _ =>
                        ok (core.result.Result.Ok ())
                      | core.result.Result.Err _ => ok r9
                    | core.result.Result.Err _ => ok r8
                  | core.result.Result.Err _ => ok r7
                | core.result.Result.Err _ => ok r6
              | core.result.Result.Err _ => ok r5
            | core.result.Result.Err _ => ok r4
          | core.result.Result.Err _ => ok r3
        | core.result.Result.Err _ => ok r2
      | core.result.Result.Err _ => ok r1
    else
      let pe ←
        core.convert.IntoFrom.into
          solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
          error.PoolV1ProgramError.InvalidFreshAccount
      ok (core.result.Result.Err pe)
  | core.result.Result.Err err => ok (core.result.Result.Err err)

theorem initializeWrites_simulation {R : Type}
  (accounts : Slice solana_account_info.AccountInfo)
  (created : pair_forest.InitializeCreatedV1)
  (master_image : Array Std.U8 384#usize)
  (lane_images : Slice (Array Std.U8 768#usize)) (log : List (Entry R)) :
  Projects Prod.fst (initializeWrites accounts created master_image lane_images log)
    (pair_forest.write_initialize_accounts_v1 accounts created master_image lane_images) := by
  unfold initializeWrites pair_forest.write_initialize_accounts_v1
  terminal_project

#check @initializeWrites_simulation
#print axioms initializeWrites_simulation

def checkpointWrites {R : Type}
  (checkpoint : solana_account_info.AccountInfo)
  (master : solana_account_info.AccountInfo) (checkpoint_data_len : Std.Usize)
  (checkpoint_image : Array Std.U8 192#usize)
  (next_master_image : Array Std.U8 384#usize) :
  Trace R (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let r ← pair_forest.account_data_len_v1 master
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice checkpoint_image)
    let i := Slice.len s
    let b ←
      pair_forest.write_range_fits_v1 checkpoint_data_len 0#usize
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
        i
    if b
    then
      let s1 ← lift (Array.to_slice next_master_image)
      let i1 := Slice.len s1
      let b1 ←
        pair_forest.write_range_fits_v1 val 0#usize
          aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
          i1
      if b1
      then
        let s2 ← lift (Array.to_slice checkpoint_image)
        let r1 ←
          AspisRefine.Pool.Combined30.write checkpoint 0#usize
            aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
            s2
        match r1 with
        | core.result.Result.Ok _ =>
          let s3 ← lift (Array.to_slice next_master_image)
          AspisRefine.Pool.Combined30.write master 0#usize
            aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
            s3
        | core.result.Result.Err _ => ok r1
      else
        let pe ←
          core.convert.IntoFrom.into
            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
            error.PoolV1ProgramError.InvalidAccountType
        ok (core.result.Result.Err pe)
    else
      let pe ←
        core.convert.IntoFrom.into
          solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
          error.PoolV1ProgramError.InvalidFreshAccount
      ok (core.result.Result.Err pe)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame solana_program_error.ProgramError) residual

theorem checkpointWrites_simulation {R : Type}
  (checkpoint : solana_account_info.AccountInfo)
  (master : solana_account_info.AccountInfo)
  (checkpoint_data_len : Std.Usize)
  (checkpoint_image : Array Std.U8 192#usize)
  (next_master_image : Array Std.U8 384#usize) (log : List (Entry R)) :
  Projects Prod.fst (checkpointWrites checkpoint master checkpoint_data_len checkpoint_image next_master_image log)
    (pair_forest.write_checkpoint_accounts_v1 checkpoint master checkpoint_data_len checkpoint_image next_master_image) := by
  unfold checkpointWrites pair_forest.write_checkpoint_accounts_v1
  terminal_project

#check @checkpointWrites_simulation
#print axioms checkpointWrites_simulation

def depositWrites {R : Type}
  (accounts : Slice solana_account_info.AccountInfo)
  (writable_page_index : Std.Usize) (created_page_data_len : Option Std.Usize)
  (mode : pair_forest.PairForestDepositPageModeV1)
  (inputs : pair_forest.DepositInputsV1) :
  Trace R (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let ai ←
    Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX
  let (page_index, page_write, page_error) ←
    pair_forest.deposit_page_write_v1 mode writable_page_index ai.key inputs
  let ai1 ← Slice.index_usize accounts page_index
  let r ← pair_forest.account_data_len_v1 ai
  match r with
  | core.result.Result.Ok len =>
    let r1 ←
      pair_forest.created_or_account_data_len_v1 created_page_data_len ai1
    match r1 with
    | core.result.Result.Ok len1 =>
      let s ← lift (Array.to_slice inputs.next_lane_image)
      let i := Slice.len s
      let i1 ←
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
      let b ← pair_forest.write_range_fits_v1 len 0#usize i1 i
      if b
      then
        let b1 ← pair_forest.root_page_write_fits_v1 page_write len1
        if b1
        then
          let s1 ← lift (Array.to_slice inputs.next_lane_image)
          let r2 ← AspisRefine.Pool.Combined30.write ai 0#usize i1 s1
          match r2 with
          | core.result.Result.Ok _ =>
            rootWrites ai1 page_write
          | core.result.Result.Err _ => ok r2
        else
          let pe ←
            core.convert.IntoFrom.into
              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
              page_error
          ok (core.result.Result.Err pe)
      else
        let pe ←
          core.convert.IntoFrom.into
            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
            error.PoolV1ProgramError.InvalidAccountType
        ok (core.result.Result.Err pe)
    | core.result.Result.Err err => ok (core.result.Result.Err err)
  | core.result.Result.Err err => ok (core.result.Result.Err err)

theorem depositWrites_simulation {R : Type}
  (accounts : Slice solana_account_info.AccountInfo)
  (writable_page_index : Std.Usize)
  (created_page_data_len : Option Std.Usize)
  (mode : pair_forest.PairForestDepositPageModeV1)
  (inputs : pair_forest.DepositInputsV1) (log : List (Entry R)) :
  Projects Prod.fst (depositWrites accounts writable_page_index created_page_data_len mode inputs log)
    (pair_forest.write_deposit_accounts_v1 accounts writable_page_index created_page_data_len mode inputs) := by
  unfold depositWrites pair_forest.write_deposit_accounts_v1
  terminal_project
  all_goals exact rootWrites_simulation _ _ _

#check @depositWrites_simulation
#print axioms depositWrites_simulation
end
end AspisRefine.State.Log5
