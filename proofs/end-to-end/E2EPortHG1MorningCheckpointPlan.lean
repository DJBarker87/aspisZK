import E2EPortHG1MorningCheckpointPrefix

/-! Preserve the seven individual root-building prefixes inside the
checkpoint plan. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.CheckpointPlan

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisE2E.PoolCostF AspisE2E.PortH.G1.CheckpointPrefix.Retained

private abbrev Digest := Array aspis_core.field.M31 8#usize
private abbrev RootInputs := Array Digest 8#usize
private abbrev PlanResult :=
  core.result.Result pair_forest.PlannedPairForestCheckpointAccountsV1 solana_program_error.ProgramError

/-- Source global root with its seven positions using the supplied parent operation. -/
private def root {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (lane_roots : RootInputs) (parent : Digest → Digest → M Digest) : M Digest := do
  let a ← Array.index_usize lane_roots 0#usize
  let a1 ← Array.index_usize lane_roots 1#usize
  let a2 ← parent a a1
  let a3 ← Array.index_usize lane_roots 2#usize
  let a4 ← Array.index_usize lane_roots 3#usize
  let a5 ← parent a3 a4
  let a6 ← Array.index_usize lane_roots 4#usize
  let a7 ← Array.index_usize lane_roots 5#usize
  let a8 ← parent a6 a7
  let a9 ← Array.index_usize lane_roots 6#usize
  let a10 ← Array.index_usize lane_roots 7#usize
  let a11 ← parent a9 a10
  let a12 ←
    Array.index_usize (Array.make 4#usize [ a2, a5, a8, a11 ]) 0#usize
  let a13 ←
    Array.index_usize (Array.make 4#usize [ a2, a5, a8, a11 ]) 1#usize
  let a14 ← parent a12 a13
  let a15 ←
    Array.index_usize (Array.make 4#usize [ a2, a5, a8, a11 ]) 2#usize
  let a16 ←
    Array.index_usize (Array.make 4#usize [ a2, a5, a8, a11 ]) 3#usize
  let a17 ← parent a15 a16
  let a18 ← Array.index_usize (Array.make 2#usize [ a14, a17 ]) 0#usize
  let a19 ← Array.index_usize (Array.make 2#usize [ a14, a17 ]) 1#usize
  parent a18 a19

/-- Separate the single permutation from the exact compression prelude
and fixed-index output projection. -/
private def compress {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (left right : Digest)
    (permute : Array aspis_core.field.M31 16#usize → M (Array aspis_core.field.M31 16#usize)) :
    M Digest := do
  let state := Array.repeat 16#usize aspis_core.field.M31.ZERO
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.M31))
      state { «end» := aspis_statement.poseidon2.DIGEST_ELEMS }
  let s1 ← lift (Array.to_slice left)
  let s2 ←
    core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy
      s s1
  let state1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice aspis_core.field.M31))
      state1 { start := aspis_statement.poseidon2.DIGEST_ELEMS }
  let s4 ← lift (Array.to_slice right)
  let s5 ←
    core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy
      s3 s4
  let i ←
    lift (Std.Usize.wrapping_sub aspis_statement.poseidon2.POSEIDON2_WIDTH
      1#usize)
  let state2 := index_mut_back1 s5
  let m ← Array.index_usize state2 i
  let m1 ←
    aspis_core.field.M31.add m
      aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
  let i1 ←
    lift (Std.Usize.wrapping_sub aspis_statement.poseidon2.POSEIDON2_WIDTH
      1#usize)
  let state3 ← Array.update state2 i1 m1
  let state4 ← permute state3
  let m2 ← Array.index_usize state4 0#usize
  let m3 ← Array.index_usize state4 1#usize
  let m4 ← Array.index_usize state4 2#usize
  let m5 ← Array.index_usize state4 3#usize
  let m6 ← Array.index_usize state4 4#usize
  let m7 ← Array.index_usize state4 5#usize
  let m8 ← Array.index_usize state4 6#usize
  let m9 ← Array.index_usize state4 7#usize
  pure (Array.make 8#usize [ m2, m3, m4, m5, m6, m7, m8, m9 ])

def reportPermutation (state : Array aspis_core.field.M31 16#usize) :
    Prefix (Array aspis_core.field.M31 16#usize) := fun start =>
  let result := aspis_statement.poseidon2.permute_optimized_untraced state
  match result.match with
  | .ok _ => some (result, start + 1)
  | _ => some (result, start)

theorem permutation_total (state : Array aspis_core.field.M31 16#usize) :
    Total (reportPermutation state) := by
  intro start
  unfold reportPermutation
  dsimp only
  rcases result_trichotomy (aspis_statement.poseidon2.permute_optimized_untraced state) with
    ⟨value, returned⟩ | ⟨err, failed⟩ | diverged
  · rw [returned]
    exact ⟨_, rfl⟩
  · rw [failed]
    exact ⟨_, rfl⟩
  · rw [diverged]
    exact ⟨_, rfl⟩

theorem permutation_agrees (state : Array aspis_core.field.M31 16#usize) :
    Agrees 1 (reportPermutation state)
      (C.aspis_statement.poseidon2.permute_optimized_untraced state)
      (aspis_statement.poseidon2.permute_optimized_untraced state) := by
  intro start report recorded
  unfold reportPermutation at recorded
  unfold C.aspis_statement.poseidon2.permute_optimized_untraced
  rcases result_trichotomy (aspis_statement.poseidon2.permute_optimized_untraced state) with
    ⟨value, returned⟩ | ⟨err, failed⟩ | diverged
  · simp only [returned, Result.match.ok] at recorded
    cases recorded
    refine ⟨returned, ?_, Nat.le_refl _⟩
    rw [returned, lift_ok_bind]
    change (tick >>= fun _ => pure value) start = _
    rw [bind_apply, tick_apply, bind_ok, k_ok, pure_apply, outc_ok]
  · rw [failed] at recorded
    change some (.fail err, start) = some report at recorded
    cases recorded
    refine ⟨failed, ?_, by omega⟩
    rw [failed, lift_fail_bind, outc_fail]
  · simp only [diverged, Result.match.div] at recorded
    cases recorded
    refine ⟨diverged, ?_, by omega⟩
    rw [diverged, lift_div_bind, outc_div]

def reportParent (left right : Digest) : Prefix Digest :=
  compress left right reportPermutation

theorem parent_agrees (left right : Digest) :
    Agrees 1 (reportParent left right)
      (C.aspis_statement.pool_v1.format.pool_v1_tree_parent left right)
      (aspis_statement.pool_v1.format.pool_v1_tree_parent left right) := by
  change Agrees 1 (reportParent left right)
    (compress left right C.aspis_statement.poseidon2.permute_optimized_untraced)
    (compress left right aspis_statement.poseidon2.permute_optimized_untraced)
  unfold reportParent compress
  repeat' first
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 1) (v := 0) (permutation_agrees _) ?_ (by omega)
    | intro _

theorem parent_total (left right : Digest) :
    Total (reportParent left right) := by
  unfold reportParent compress
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply permutation_total
    | apply total_bind
    | intro _

private def reportRoot (lanes : RootInputs) : Prefix Digest :=
  root lanes reportParent

private theorem root_agrees (lanes : RootInputs) :
    Agrees 7 (reportRoot lanes) (C.pair_forest.pool_v1_pair_forest_global_root_v1 lanes)
      (pair_forest.pool_v1_pair_forest_global_root_v1 lanes) := by
  change Agrees 7 (reportRoot lanes)
    (root lanes C.aspis_statement.pool_v1.format.pool_v1_tree_parent)
    (root lanes aspis_statement.pool_v1.format.pool_v1_tree_parent)
  unfold reportRoot root
  repeat' first
    | apply agrees_lift_bind
    | apply parent_agrees
    | refine agrees_bind (u := 1) (v := 6) (parent_agrees _ _) ?_ (by omega)
    | refine agrees_bind (u := 1) (v := 5) (parent_agrees _ _) ?_ (by omega)
    | refine agrees_bind (u := 1) (v := 4) (parent_agrees _ _) ?_ (by omega)
    | refine agrees_bind (u := 1) (v := 3) (parent_agrees _ _) ?_ (by omega)
    | refine agrees_bind (u := 1) (v := 2) (parent_agrees _ _) ?_ (by omega)
    | refine agrees_bind (u := 1) (v := 1) (parent_agrees _ _) ?_ (by omega)
    | intro _

private theorem root_total (lanes : RootInputs) : Total (reportRoot lanes) := by
  unfold reportRoot root
  repeat' first
    | apply total_lift
    | apply parent_total
    | apply total_bind
    | intro _

/-- The planner charges only the global root computations. -/
private def plan {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (program_id : solana_pubkey.Pubkey) (master_account : solana_account_info.AccountInfo)
    (lane_accounts : Slice solana_account_info.AccountInfo)
    (checkpoint_account : solana_account_info.AccountInfo)
    (globalRoot : RootInputs → M Digest) : M PlanResult := do
  let i := Slice.len lane_accounts
  if i !=
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT
  then
    let i1 := Slice.len lane_accounts
    if i1 <
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT
    then
      pure (core.result.Result.Err
        solana_program_error.ProgramError.NotEnoughAccountKeys)
    else
      pure (core.result.Result.Err
        solana_program_error.ProgramError.InvalidArgument)
  else
    let r ←
      pair_forest.require_alias_free master_account lane_accounts
        checkpoint_account
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r1 ←
        pair_forest.decode_checkpoint_master_box_v1 program_id master_account
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r2 ←
          pair_forest.decode_checkpoint_lanes_box_v1 program_id
            master_account.key lane_accounts
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let lane_roots ←
            core.array.from_fn 8#usize
              pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM318
              val1
          let global_root ←
            globalRoot lane_roots
          let (expected_checkpoint, checkpoint_bump) ←
            pair_forest.pool_v1_pair_forest_checkpoint_address program_id
              master_account.key val.next_checkpoint_sequence
          let r3 ←
            aspis_statement.pool_v1.pair_forest_accounts.plan_pool_v1_pair_forest_checkpoint_v1
              val val1 global_root checkpoint_bump
          let r4 ←
            core.result.Result.map_err
              pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError
              r3 ()
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let r5 ←
              processor.plan_fresh_program_pda checkpoint_account program_id
                expected_checkpoint
                aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let r6 ←
                aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
                  val2.next_master
              let r7 ←
                core.result.Result.map_err
                  pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError
                  r6 ()
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let r8 ←
                  aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1
                    val2.checkpoint
                let r9 ←
                  core.result.Result.map_err
                    pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure_3.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError
                    r8 ()
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  pure (core.result.Result.Ok
                    {
                      master := master_account.key,
                      checkpoint := expected_checkpoint,
                      lane_sequences := val2.checkpoint.lane_sequences,
                      next_master_image := val3,
                      checkpoint_image := val4
                    })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    pair_forest.PlannedPairForestCheckpointAccountsV1
                    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                    residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  pair_forest.PlannedPairForestCheckpointAccountsV1
                  solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                  residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                pair_forest.PlannedPairForestCheckpointAccountsV1
                (core.convert.FromSame solana_program_error.ProgramError)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              pair_forest.PlannedPairForestCheckpointAccountsV1
              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            pair_forest.PlannedPairForestCheckpointAccountsV1
            (core.convert.FromSame solana_program_error.ProgramError) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          pair_forest.PlannedPairForestCheckpointAccountsV1
          (core.convert.FromSame solana_program_error.ProgramError) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        pair_forest.PlannedPairForestCheckpointAccountsV1
        (core.convert.FromSame solana_program_error.ProgramError) residual

/-- Retain the completed root-building operations even if the planner diverges. -/
def reportPlan (pool : solana_pubkey.Pubkey) (master : solana_account_info.AccountInfo)
    (lanes : Slice solana_account_info.AccountInfo) (checkpoint : solana_account_info.AccountInfo) :
    Nat → Option (Result PlanResult × Nat) :=
  plan pool master lanes checkpoint reportRoot

theorem reportPlan_total (pool : solana_pubkey.Pubkey) (master : solana_account_info.AccountInfo)
    (lanes : Slice solana_account_info.AccountInfo) (checkpoint : solana_account_info.AccountInfo) :
    Total (reportPlan pool master lanes checkpoint) := by
  unfold reportPlan plan
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply root_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

theorem reportPlan_exact (pool : solana_pubkey.Pubkey) (master : solana_account_info.AccountInfo)
    (lanes : Slice solana_account_info.AccountInfo) (checkpoint : solana_account_info.AccountInfo) :
    Agrees 7 (reportPlan pool master lanes checkpoint)
      (C.pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool master lanes checkpoint)
      (pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool master lanes checkpoint) := by
  change Agrees 7 (reportPlan pool master lanes checkpoint)
    (plan pool master lanes checkpoint C.pair_forest.pool_v1_pair_forest_global_root_v1)
    (plan pool master lanes checkpoint pair_forest.pool_v1_pair_forest_global_root_v1)
  unfold reportPlan plan
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 7) (v := 0) (root_agrees _) ?_ (by omega)
    | dsimp only
    | split
    | intro _

open AspisE2E.PortH.G1.CheckpointPrefix

/-- Report the complete modeled checkpoint prefix, including when the
planning operation itself diverges. -/
def reportCheckpointComplete {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime : R) : Prefix (CheckpointOutcome R) :=
  CheckpointPrefix.checkpoint rt pool accounts data rent runtime (reportPlan pool)

theorem reportCheckpointComplete_total {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime : R) :
    Total (reportCheckpointComplete rt pool accounts data rent runtime) :=
  checkpoint_total rt pool accounts data rent runtime _ (reportPlan_total pool)

theorem reportCheckpointComplete_exact {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime : R) :
    Agrees 7 (reportCheckpointComplete rt pool accounts data rent runtime)
      (C.pair_forest.process_pair_forest_checkpoint_with_runtime_v1 rt pool accounts data rent runtime)
      (pair_forest.process_pair_forest_checkpoint_with_runtime_v1 rt pool accounts data rent runtime) :=
  checkpoint_agrees rt pool accounts data rent runtime _ (reportPlan_exact pool)

#print axioms reportCheckpointComplete_total
#print axioms reportCheckpointComplete_exact
#print axioms reportPlan_total
#print axioms reportPlan_exact

end AspisE2E.PortH.G1.CheckpointPlan
