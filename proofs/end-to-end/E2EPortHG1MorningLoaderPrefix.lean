import E2EPortHG1MorningDepositLanePrefix
import E2EPortHG1MorningNotePrefix

/-! Preserve completed AS8D loader stages when a later emitted operation
fails or diverges. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.LoaderPrefix

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisE2E.PoolCostF AspisContracts.CoreSliceIteratorModel
open AspisE2E.PortH.G1.CheckpointPrefix.Retained
open AspisE2E.PortH.G1.DepositLanePrefix AspisE2E.PortH.G1.DepositPreparePrefix
open AspisE2E.PortH.G1.CheckpointPlan (reportParent parent_agrees parent_total)
open AspisE2E.PortH.G1.NotePrefix (reportNote reportNote_agrees reportNote_total)

private abbrev ProgramError := solana_program_error.ProgramError
private abbrev Digest := Array aspis_core.field.M31 8#usize
private abbrev Lane := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1
private abbrev Witness := aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1
private abbrev LeafError := aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafErrorV1
private abbrev Append := aspis_statement.pool_v1.incremental_merkle.AppendOneV1 × Array U8 768#usize

abbrev LoaderOutcome := core.result.Result pair_forest.DepositInputsV1 ProgramError

/-- Original loader with its four charged helpers parameterized independently. -/
private def load {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8)
    (note : Digest → U32 → aspis_core.field.M31 → Digest → M Digest)
    (lane : solana_pubkey.Pubkey → U8 → solana_account_info.AccountInfo →
      M (core.result.Result Lane ProgramError))
    (leaf : Witness → M (core.result.Result Digest LeafError))
    (appendLeaf : Lane → U8 → Digest → M (core.result.Result Append ProgramError)) :
    M LoaderOutcome := do
  let r ←
    pair_forest.decode_pair_forest_deposit_instruction_v1 instruction_data
  let r1 ←
    core.result.Result.map_err
      pair_forest.load_deposit_inputs_v1.closure.Insts.CoreOpsFunctionFnOnceTupleDepositInstructionFormatErrorV1ProgramError
      r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue drv =>
    let i := Slice.len accounts
    if i <= pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX
    then
      let pe ←
        core.convert.IntoFrom.into (core.convert.FromSame
          solana_program_error.ProgramError)
          solana_program_error.ProgramError.NotEnoughAccountKeys
      pure (core.result.Result.Err pe)
    else
      let ai ←
        Slice.index_usize accounts
          pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX
      let i1 := Slice.len accounts
      if i1 <= pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX
      then
        let pe ←
          core.convert.IntoFrom.into (core.convert.FromSame
            solana_program_error.ProgramError)
            solana_program_error.ProgramError.NotEnoughAccountKeys
        pure (core.result.Result.Err pe)
      else
        let ai1 ←
          Slice.index_usize accounts
            pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX
        let i2 := Slice.len accounts
        if i2 <= pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX
        then
          let pe ←
            core.convert.IntoFrom.into (core.convert.FromSame
              solana_program_error.ProgramError)
              solana_program_error.ProgramError.NotEnoughAccountKeys
          pure (core.result.Result.Err pe)
        else
          let r2 ← pair_forest.decode_terminal_master_box_v1 program_id ai
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let commitment ←
              note drv.owner_key drv.amount val.identity.asset_id drv.salt
            let r3 ←
              aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1
                commitment
            let r4 ←
              core.result.Result.map_err
                pair_forest.load_deposit_inputs_v1.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError
                r3 ()
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let i3 ← lift (core.convert.num.FromU32U8.from val1)
              let i4 ← lift (Std.U8.wrapping_shl 1#u8 i3)
              let i5 ← lift (val.initialized_lane_mask &&& i4)
              if i5 = 0#u8
              then
                let pe ←
                  core.convert.IntoFrom.into
                    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                    error.PoolV1ProgramError.StateHistoryMismatch
                pure (core.result.Result.Err pe)
              else
                let r5 ←
                  lane ai.key val1 ai1
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  let i6 ←
                    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
                  if val2.tree.next_leaf_index >= i6
                  then
                    let pe ←
                      core.convert.IntoFrom.into
                        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                        error.PoolV1ProgramError.TreeFull
                    pure (core.result.Result.Err pe)
                  else
                    let r6 ←
                      aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output
                        commitment
                    match r6 with
                    | core.result.Result.Ok witness =>
                      let r7 ←
                        leaf witness
                      match r7 with
                      | core.result.Result.Ok leaf =>
                        let r8 ←
                          appendLeaf val2 val1 leaf
                        let cf4 ←
                          core.result.Result.Insts.CoreOpsTry.branch r8
                        match cf4 with
                        | core.ops.control_flow.ControlFlow.Continue val3 =>
                          let (append, next_lane_image) := val3
                          pure (core.result.Result.Ok
                            {
                              amount := drv.amount,
                              master := val,
                              lane := val2,
                              append,
                              next_lane_image
                            })
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                            pair_forest.DepositInputsV1 (core.convert.FromSame
                            solana_program_error.ProgramError) residual
                      | core.result.Result.Err _ =>
                        let pe ←
                          core.convert.IntoFrom.into
                            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                            error.PoolV1ProgramError.NonCanonicalLeaf
                        pure (core.result.Result.Err pe)
                    | core.result.Result.Err _ =>
                      let pe ←
                        core.convert.IntoFrom.into
                          solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                          error.PoolV1ProgramError.NonCanonicalLeaf
                      pure (core.result.Result.Err pe)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    pair_forest.DepositInputsV1 (core.convert.FromSame
                    solana_program_error.ProgramError) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                pair_forest.DepositInputsV1
                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              pair_forest.DepositInputsV1 (core.convert.FromSame
              solana_program_error.ProgramError) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      pair_forest.DepositInputsV1 (core.convert.FromSame
      solana_program_error.ProgramError) residual

private def leafDigest {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (self : Witness) (parent : Digest → Digest → M Digest) :
    M (core.result.Result Digest LeafError) := do
  let r ← aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.validate self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ← parent self.first_commitment self.second_commitment
    pure (.Ok a)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Digest (core.convert.FromSame LeafError) residual

private theorem leaf_agrees (self : Witness) :
    Agrees 1 (leafDigest self reportParent)
      (C.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest self)
      (aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest self) := by
  change Agrees 1 (leafDigest self reportParent)
    (leafDigest self C.aspis_statement.pool_v1.format.pool_v1_tree_parent)
    (leafDigest self aspis_statement.pool_v1.format.pool_v1_tree_parent)
  unfold leafDigest
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 1) (v := 0) (parent_agrees _ _) ?_ (by omega)
    | split
    | intro _

private theorem leaf_total (self : Witness) : Total (leafDigest self reportParent) := by
  unfold leafDigest
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply parent_total
    | apply total_bind
    | split
    | intro _

/-- Retain all completed modeled loader permutations, including those in
a note, lane decode, leaf digest, or append step that later diverges. -/
def reportLoad (view : FieldView2) (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (start : Nat) : Option (Result LoaderOutcome × Nat) :=
  load pool accounts data
    (reportNote view)
    (reportDecodeDeposit pool)
    (fun witness => leafDigest witness reportParent)
    reportPrepare start

private theorem load_agrees (view : FieldView2) (projection : FieldProjection2 view)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) :
    Agrees 64
      (reportLoad view pool accounts data)
      (load pool accounts data C.aspis_statement.pool_v1.format.pool_v1_note_commitment
        (C.pair_forest.decode_deposit_lane_box_v1 pool)
        C.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest
        C.pair_forest.prepare_deposit_append_v1)
      (load pool accounts data aspis_statement.pool_v1.format.pool_v1_note_commitment
        (pair_forest.decode_deposit_lane_box_v1 pool)
        aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest
        pair_forest.prepare_deposit_append_v1) := by
  unfold reportLoad load
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | apply agrees_lift_bind
    | refine agrees_bind (u := 3) (v := 61)
        (reportNote_agrees view projection _ _ _ _)
        ?_ (by omega)
    | refine agrees_bind (u := 20) (v := 41)
        (reportDecodeDeposit_agrees _ _ _ _)
        ?_ (by omega)
    | refine agrees_bind (u := 1) (v := 40)
        (leaf_agrees _)
        ?_ (by omega)
    | refine agrees_bind (u := 40) (v := 0)
        (reportPrepare_agrees _ _ _)
        ?_ (by omega)
    | dsimp only
    | split
    | intro _

theorem reportLoad_total (view : FieldView2) (projection : FieldProjection2 view)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) :
    Total (reportLoad view pool accounts data) := by
  unfold reportLoad load
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply reportDecodeDeposit_total
    | apply reportPrepare_total
    | apply leaf_total
    | apply reportNote_total view projection
    | apply total_bind
    | dsimp only
    | split
    | intro _

theorem reportLoad_exact (view : FieldView2) (projection : FieldProjection2 view)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (start : Nat) (report : Result LoaderOutcome × Nat)
    (recorded : reportLoad view pool accounts data start = some report) :
    pair_forest.load_deposit_inputs_v1 pool accounts data = report.1 ∧
      C.pair_forest.load_deposit_inputs_v1 pool accounts data start = outc report.1 report.2 ∧
      report.2 ≤ start + 64 :=
  load_agrees view projection pool accounts data start report recorded

open AspisE2E.OracleRow AspisE2E.PoolCostF.PortS
open AspisE2E.PortH.Night.Cost AspisRefine.Pool.InvocationEnv7
open AspisE2E.PortH.G1.SourcePoolSteps

/-- Connect a divergent staged AS8D load to the actual attempt. The
retained count includes completed work inside all four charged
helpers. -/
theorem divergentLoad_attempt (view : FieldView2) (projection : FieldProjection2 view)
    (sp : TerminalSpec) (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (start charge : Nat)
    (reached : DispatchReached env data)
    (magic : Slice U8)
    (magicRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := 4#usize } = .ok magic)
    (magicBytes : magic.val = [65#u8, 83#u8, 56#u8, 68#u8])
    (rentValue : env.rent = .ok (.Ok rent))
    (recorded : reportLoad view pool accounts data start = some (.div, charge)) :
    processAt7V sp.host env pool accounts data = .div ∧
      processCountedAt sp env pool accounts data start = .div ∧ charge ≤ start + 64 := by
  have compare (last : U8) :
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
        (Array.make 4#usize [65#u8, 83#u8, 56#u8, last]).to_slice = .ok (decide (68#u8 = last)) := by
    rw [AspisRefine.PoolHash3.byte_slice_eq3]
    simp only [Slice.eq_iff, magicBytes, Array.val_to_slice, Array.make_val,
      List.cons.injEq, true_and, and_true]
  have isInit := compare 73#u8
  have isCheckpoint := compare 67#u8
  have isDeposit := compare 68#u8
  change _ = Result.ok false at isInit
  change _ = Result.ok false at isCheckpoint
  change _ = Result.ok true at isDeposit
  obtain ⟨source, counted, budget⟩ := reportLoad_exact view projection pool accounts data start
    (.div, charge) recorded
  have sourceDispatch : dispatchAt7V sp.host env pool accounts data = .div := by
    unfold dispatchAt7V pair_forest.process_pair_forest_deposit_with_runtime_v1
    simp only [magicRead, bind_ok, AspisRefine.PoolHash2.full_slice2, isInit, isCheckpoint,
      isDeposit, Bool.false_eq_true, ite_false, ite_true, rentValue,
      core.result.Result.Insts.CoreOpsTry.branch, source, bind_div]
  have countedDispatch : dispatchCountedAt sp env pool accounts data start =
      outc (.div : Result DispatchAnswer) charge := by
    unfold dispatchCountedAt C.pair_forest.process_pair_forest_deposit_with_runtime_v1
    simp only [magicRead, lift_ok_bind, AspisRefine.PoolHash2.full_slice2, isInit, isCheckpoint,
      isDeposit, Bool.false_eq_true, ite_false, ite_true, rentValue,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [bind_apply, bind_apply, counted, outc_div, bind_div, bind_div, outc_div]
  obtain ⟨sourceEntry, countedEntry⟩ := finishBranchReport_exact sp env pool accounts data
    start charge .div reached sourceDispatch countedDispatch
  have finishDiv : (finishBranchReport (.div : Result DispatchAnswer) charge).outcome = .div := by
    simp only [finishBranchReport, bind_div]
  exact ⟨sourceEntry.trans finishDiv, by simpa only [finishDiv, outc_div] using countedEntry, budget⟩

#print axioms divergentLoad_attempt
#print axioms reportLoad_total
#print axioms reportLoad_exact

end AspisE2E.PortH.G1.LoaderPrefix
