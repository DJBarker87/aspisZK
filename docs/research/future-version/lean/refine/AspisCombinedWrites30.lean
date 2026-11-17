import AspisCombinedRuntime30

namespace AspisRefine.Pool.Combined30
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result Logged28
noncomputable section

def rootWrites {R : Type}
  (page : solana_account_info.AccountInfo)
  (write : pair_forest.RootPageWriteV1) :
  Trace R (core.result.Result Unit solana_program_error.ProgramError)
  := do
  match write with
  | pair_forest.RootPageWriteV1.TwoRootPrefix «prefix» =>
    let s ← lift (Array.to_slice «prefix»)
    let i ← history.ROOT_PAGE_TWO_ROOT_PREFIX_BYTES
    AspisRefine.Pool.Combined30.write page 0#usize i s
  | pair_forest.RootPageWriteV1.AppendOne append =>
    let s ← lift (Array.to_slice append.root_bytes)
    let r ←
      AspisRefine.Pool.Combined30.write page append.root_start
        append.root_end s
    match r with
    | core.result.Result.Ok _ =>
      let s1 ← lift (Array.to_slice append.filled_bytes)
      AspisRefine.Pool.Combined30.write page append.filled_start
        append.filled_end s1
    | core.result.Result.Err _ => ok r
  | pair_forest.RootPageWriteV1.OneRootPrefix «prefix» =>
    let s ← lift (Array.to_slice «prefix»)
    let i ← history.ROOT_PAGE_ONE_ROOT_PREFIX_BYTES
    AspisRefine.Pool.Combined30.write page 0#usize i s

def terminalWrites {R : Type}
  (accounts : Slice solana_account_info.AccountInfo)
  (layout : pair_forest.PairForestSpendLayoutV1)
  (lane :
  aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
  (verified : pair_forest.TerminalVerifiedV1)
  (marker_image : Array Std.U8 208#usize)
  (created_marker_data_len : Option Std.Usize) :
  Trace R (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let ai ← Slice.index_usize accounts 2#usize
  let pvpftrv ←
    pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value
      verified.authenticated
  let (page_index, page_write, page_error) ←
    pair_forest.terminal_page_write_v1 layout.page ai.key lane.tree.root
      pvpftrv.verified_afterstate
  let ai1 ← Slice.index_usize accounts page_index
  let ai2 ← Slice.index_usize accounts layout.marker_index
  let r ← pair_forest.account_data_len_v1 ai
  match r with
  | core.result.Result.Ok len =>
    let r1 ← pair_forest.account_data_len_v1 ai1
    match r1 with
    | core.result.Result.Ok len1 =>
      let r2 ←
        pair_forest.created_or_account_data_len_v1 created_marker_data_len ai2
      match r2 with
      | core.result.Result.Ok len2 =>
        let s ← lift (Array.to_slice verified.next_lane_image)
        let i := Slice.len s
        let i1 ←
          aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
        let b ← pair_forest.write_range_fits_v1 len 0#usize i1 i
        if b
        then
          let b1 ← pair_forest.root_page_write_fits_v1 page_write len1
          if b1
          then
            let s1 ← lift (Array.to_slice marker_image)
            let i2 := Slice.len s1
            let b2 ←
              pair_forest.write_range_fits_v1 len2 0#usize
                aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                i2
            if b2
            then
              let s2 ← lift (Array.to_slice verified.next_lane_image)
              let r3 ← write ai 0#usize i1 s2
              match r3 with
              | core.result.Result.Ok _ =>
                let r4 ← rootWrites ai1 page_write
                match r4 with
                | core.result.Result.Ok _ =>
                  let s3 ← lift (Array.to_slice marker_image)
                  write ai2 0#usize
                    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                    s3
                | core.result.Result.Err _ => ok r4
              | core.result.Result.Err _ => ok r3
            else
              let pe ←
                core.convert.IntoFrom.into
                  solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                  error.PoolV1ProgramError.InvalidNullifierMarkerAccount
              ok (core.result.Result.Err pe)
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
  | core.result.Result.Err err => ok (core.result.Result.Err err)

theorem plain_projects {R A : Type} (x : Result A) (log : List (Entry R)) :
    Projects Prod.fst (plain x log) x := by
  simp only [Projects, plain, bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.bind_pure]

theorem emit_projects {R A : Type} (x : Result A) (record : A → Entry R) (log : List (Entry R)) :
    Projects Prod.fst (emit x record log) x := by
  simp only [Projects, emit, bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.bind_pure]

macro "trace_project" : tactic => `(tactic|
  repeat' first
  | exact plain_projects _ _
  | exact emit_projects _ _ _
  | exact projects_refl _
  | apply projects_return
  | (fail_if_no_progress dsimp only [StateT.instMonad, Bind.bind, StateT.run, StateT.bind, StateT.pure, MonadLift.monadLift,
      liftM, MonadLiftT.monadLift, plain, Aeneas.Std.uncurry, id_eq, write])
  | (guard_project_bind; apply projects_bind (erase := id))
  | (guard_project_bind; apply projects_bind (erase := Prod.fst))
  | (rintro ⟨value,log⟩)
  | intro value
  | split)

theorem rootWrites_simulation {R : Type} (page : solana_account_info.AccountInfo)
    (w : pair_forest.RootPageWriteV1) (log : List (Entry R)) :
    Projects Prod.fst (rootWrites page w log) (pair_forest.write_root_page_v1 page w) := by
  unfold rootWrites pair_forest.write_root_page_v1
  trace_project

theorem terminalWrites_simulation {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : Array U8 208#usize)
    (created : Option Usize) (log : List (Entry R)) :
    Projects Prod.fst (terminalWrites accounts layout lane verified marker created log)
      (pair_forest.write_terminal_accounts_v1 accounts layout lane verified marker created) := by
  unfold terminalWrites pair_forest.write_terminal_accounts_v1
  trace_project
  all_goals exact rootWrites_simulation _ _ _

#print axioms plain_projects
#print axioms emit_projects
#print axioms rootWrites_simulation
#print axioms terminalWrites_simulation
end
end AspisRefine.Pool.Combined30
