import E2EPortHG1MorningSourcePoolSteps

/-! A retained charge for the frozen checkpoint handler when its charged planning
stage returns and the subsequent ordinary-result continuation fails or diverges. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.CheckpointPrefix

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisE2E.PoolCostF

private abbrev ProgramError := solana_program_error.ProgramError
private abbrev Plan := pair_forest.PlannedPairForestCheckpointAccountsV1

abbrev CheckpointOutcome (R : Type) := core.result.Result Unit ProgramError × R

namespace Retained

/-- Source outcome with the last count retained by the instrumented cut. -/
def Prefix (α : Type) := Nat → Option (Result α × Nat)

instance : Monad Prefix where
  pure a := fun s => some (.ok a, s)
  bind m f := fun s => do
    let (r, last) ← m s
    match r.match with
    | .ok a => f a last
    | .vis (.fail e) _ => some (.fail e, last)
    | .div => some (.div, last)

instance : MonadLift Result Prefix where
  monadLift r := fun s => some (r, s)

/-- The charged operation supplies a count only when the mirror returns. -/
def retain {α : Type} (m : CR α) (keepLastOnDivergence : Bool := false) : Prefix α := fun s =>
  match (m s).match with
  | .ok (.ok a, last) => some (.ok a, last)
  | .ok (.error e, last) => some (.fail e, last)
  | .div => if keepLastOnDivergence then some (.div, s) else none
  | .vis _ _ => none

def Agrees {α : Type} (b : Nat) (m : Prefix α) (c : CR α) (r : Result α) : Prop :=
  ∀ s report, m s = some report →
    r = report.1 ∧ c s = outc report.1 report.2 ∧ report.2 ≤ s + b

theorem agrees_lift {α : Type} (r : Result α) (b : Nat) :
    Agrees b (monadLift r) (monadLift r) r := by
  intro s report same
  change some (r, s) = some report at same
  cases same
  exact ⟨rfl, lift_apply r s, by omega⟩

theorem agrees_pure {α : Type} (a : α) (b : Nat) :
    Agrees b (pure a) (pure a) (.ok a) := by
  intro s report same
  change some (.ok a, s) = some report at same
  cases same
  exact ⟨rfl, rfl, by omega⟩

theorem agrees_bind {α β : Type} {m : Prefix α} {c : CR α} {r : Result α}
    {f : α → Prefix β} {g : α → CR β} {h : α → Result β} {u v w : Nat}
    (head : Agrees u m c r) (tail : ∀ a, Agrees v (f a) (g a) (h a))
    (add : u + v ≤ w) : Agrees w (m >>= f) (c >>= g) (r >>= h) := by
  intro s report same
  change ((m s).bind fun (r, last) => match r.match with
    | .ok a => f a last
    | .vis (.fail e) _ => some (.fail e, last)
    | .div => some (.div, last)) = some report at same
  cases read : m s with
  | none => simp [read] at same
  | some stopped =>
    obtain ⟨answer, last⟩ := stopped
    have ⟨source, counted, limit⟩ := head s (answer, last) read
    simp only [read, Option.bind_some] at same
    change r = answer at source
    change c s = outc answer last at counted
    change last ≤ s + u at limit
    rcases result_trichotomy answer with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl
    · simp only [Result.match.ok] at same
      obtain ⟨original, cost, bound⟩ := tail a last report same
      refine ⟨?_, ?_, by omega⟩
      · rw [source, bind_tc_ok, original]
      · rw [bind_apply, counted, outc_ok, bind_ok, k_ok, cost]
    · change some (.fail e, last) = some report at same
      cases same
      refine ⟨?_, ?_, by omega⟩
      · rw [source, bind_tc_fail]
      · rw [bind_apply, counted, outc_fail, bind_ok, k_error, outc_fail]
    · simp only [Result.match.div] at same
      cases same
      refine ⟨?_, ?_, by omega⟩
      · rw [source, bind_tc_div]
      · rw [bind_apply, counted, outc_div, bind_div, outc_div]

theorem agrees_retain {α : Type} {m : CR α} {r : Result α} {b : Nat}
    (simulates : SimCost m r b) (keepLastOnDivergence : Bool) :
    Agrees b (retain m keepLastOnDivergence) m r := by
  intro s report same
  unfold retain at same
  obtain ⟨last, limit, sim⟩ := simulates s
  rw [sim] at same
  rcases result_trichotomy r with ⟨a, decoded⟩ | ⟨e, failed⟩ | diverged
  · simp only [decoded, outc_ok, Result.match.ok] at same
    cases same
    exact ⟨decoded, by simpa only [decoded] using sim, limit⟩
  · simp only [failed, outc_fail, Result.match.ok] at same
    cases same
    exact ⟨failed, by simpa only [failed] using sim, limit⟩
  · cases keepLastOnDivergence
    · simp only [diverged, outc_div, Result.match.div, Bool.false_eq_true, ite_false] at same
      cases same
    · simp only [diverged, outc_div, Result.match.div, ite_true] at same
      cases same
      refine ⟨diverged, ?_, by omega⟩
      simpa only [diverged, outc_div] using sim

theorem agrees_lift_bind {α β : Type} {r : Result α}
    {f : α → Prefix β} {g : α → CR β} {h : α → Result β} {b : Nat}
    (tail : ∀ a, Agrees b (f a) (g a) (h a)) :
    Agrees b (monadLift r >>= f) (monadLift r >>= g) (r >>= h) :=
  agrees_bind (agrees_lift r 0) tail (by omega)

def Total {α : Type} (m : Prefix α) : Prop :=
  ∀ s, ∃ report, m s = some report

theorem total_lift {α : Type} (r : Result α) : Total (monadLift r) :=
  fun s => ⟨(r, s), rfl⟩

theorem total_pure {α : Type} (a : α) : Total (pure a) :=
  fun s => ⟨(.ok a, s), rfl⟩

theorem total_bind {α β : Type} {m : Prefix α} {f : α → Prefix β}
    (head : Total m) (tail : ∀ a, Total (f a)) : Total (m >>= f) := by
  intro s
  obtain ⟨⟨answer, last⟩, returned⟩ := head s
  change ∃ report, ((m s).bind fun (r, charge) => match r.match with
    | .ok a => f a charge
    | .vis (.fail e) _ => some (.fail e, charge)
    | .div => some (.div, charge)) = some report
  rw [returned, Option.bind_some]
  rcases result_trichotomy answer with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl
  · exact tail a last
  · exact ⟨(.fail e, last), rfl⟩
  · exact ⟨(.div, last), rfl⟩

theorem total_retain {α : Type} {m : CR α} {r : Result α} {b : Nat}
    (simulates : SimCost m r b) : Total (retain m true) := by
  intro s
  obtain ⟨last, _, sim⟩ := simulates s
  unfold retain
  rw [sim]
  rcases result_trichotomy r with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl
  · rw [outc_ok]
    exact ⟨(.ok a, last), rfl⟩
  · rw [outc_fail]
    exact ⟨(.fail e, last), rfl⟩
  · rw [outc_div]
    exact ⟨(.div, s), rfl⟩

end Retained

open Retained

private theorem agrees_plan (pool : solana_pubkey.Pubkey)
    (master : solana_account_info.AccountInfo) (lanes : Slice solana_account_info.AccountInfo)
    (checkpoint : solana_account_info.AccountInfo) :
    Agrees 7 (retain (C.pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool master lanes checkpoint))
      (C.pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool master lanes checkpoint)
      (pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool master lanes checkpoint) :=
  agrees_retain (AspisE2E.PoolCostF.sim_pair_forest_plan_pair_forest_checkpoint_accounts_v1
    pool master lanes checkpoint) false

abbrev CheckpointPlanner (M : Type → Type) :=
  solana_account_info.AccountInfo → Slice solana_account_info.AccountInfo →
    solana_account_info.AccountInfo → M (core.result.Result Plan ProgramError)

/-- Source checkpoint body with the single charged operation parameterized. -/
def checkpoint {M : Type → Type} [Monad M] [MonadLiftT Result M]
    {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (rent : solana_rent.Rent) (runtime : R)
    (plan : CheckpointPlanner M) :
    M (CheckpointOutcome R) := do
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
            plan ai lanes ai1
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
                pair_forest.create_checkpoint_account_if_needed_v1
                  rt program_id accounts val val1
                  runtime
              match r6 with
              | core.result.Result.Ok created =>
                let r7 ←
                  pair_forest.checkpoint_zeroed_data_len_v1 program_id ai1
                    created rent
                match r7 with
                | core.result.Result.Ok len =>
                  let r8 ←
                    pair_forest.write_checkpoint_accounts_v1 ai1 ai len
                      val.checkpoint_image val.next_master_image
                  pure (r8, runtime1)
                | core.result.Result.Err err =>
                  pure (core.result.Result.Err err, runtime1)
              | core.result.Result.Err err =>
                pure (core.result.Result.Err err, runtime1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame
                  solana_program_error.ProgramError) residual
              pure (r6, runtime)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame solana_program_error.ProgramError)
                residual
            pure (r5, runtime)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame solana_program_error.ProgramError)
              residual
          pure (r4, runtime)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        pure (r3, runtime)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      pure (r2, runtime)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame solana_program_error.ProgramError) residual
    pure (r1, runtime)

theorem checkpoint_agrees {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime : R)
    (plan : CheckpointPlanner Prefix)
    (same : ∀ master lanes ck, Agrees 7 (plan master lanes ck)
      (C.pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool master lanes ck)
      (pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool master lanes ck)) :
    Agrees 7 (checkpoint rt pool accounts data rent runtime plan)
      (C.pair_forest.process_pair_forest_checkpoint_with_runtime_v1 rt pool accounts data rent runtime)
      (pair_forest.process_pair_forest_checkpoint_with_runtime_v1 rt pool accounts data rent runtime) := by
  change Agrees 7 (checkpoint rt pool accounts data rent runtime plan)
    (checkpoint rt pool accounts data rent runtime (C.pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool))
    (checkpoint rt pool accounts data rent runtime (pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool))
  unfold checkpoint
  repeat' first
    | apply agrees_lift
    | apply agrees_pure
    | refine agrees_bind (u := 7) (v := 0) (same _ _ _) ?_ (by omega)
    | apply agrees_lift_bind
    | split
    | intro _

theorem checkpoint_total {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime : R)
    (plan : CheckpointPlanner Prefix) (total : ∀ master lanes ck, Total (plan master lanes ck)) :
    Total (checkpoint rt pool accounts data rent runtime plan) := by
  unfold checkpoint
  repeat' first
    | apply total_lift
    | apply total_pure
    | apply total
    | apply total_bind
    | dsimp only
    | split
    | intro _

/-- Run the actual checkpoint prelude, counted plan, and continuation once.
A divergent charged plan yields no report. Divergence in a lifted
operation retains the charge of the preceding prefix. -/
def reportCheckpoint {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime : R) (start : Nat) :
    Option (Result (CheckpointOutcome R) × Nat) :=
  checkpoint rt pool accounts data rent runtime
    (fun master lanes ck => retain (C.pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool master lanes ck))
    start

theorem reportCheckpoint_exact {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime : R) (start : Nat)
    (report : Result (CheckpointOutcome R) × Nat)
    (recorded : reportCheckpoint rt pool accounts data rent runtime start = some report) :
    pair_forest.process_pair_forest_checkpoint_with_runtime_v1 rt pool accounts data rent runtime = report.1 ∧
    C.pair_forest.process_pair_forest_checkpoint_with_runtime_v1 rt pool accounts data rent runtime start =
      outc report.1 report.2 ∧ report.2 ≤ start + 7 :=
  checkpoint_agrees rt pool accounts data rent runtime _ (agrees_plan pool) start report recorded

open AspisE2E.OracleRow AspisE2E.PoolCostF.PortS
open AspisE2E.PortH.Night.Cost AspisRefine.Pool.InvocationEnv7
open AspisE2E.PortH.G1.SourcePoolSteps

private abbrev poolRuntime :=
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

private def dispatchReply (outcome : Result (CheckpointOutcome Unit)) : Result DispatchAnswer :=
  Aeneas.Std.bind outcome fun answer => .ok (.Ok answer.1)

/-- The AS8C branch uses the checked checkpoint prefix at its actual dispatch
site, with the same accounts and invocation rent result. -/
theorem dispatchCheckpointPrefix_exact
    (sp : TerminalSpec) (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice Std.U8)
    (rent : solana_rent.Rent) (start : Nat) (report : Result (CheckpointOutcome Unit) × Nat)
    (magic : Slice Std.U8)
    (magicRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := 4#usize } = .ok magic)
    (magicBytes : magic.val = [65#u8, 83#u8, 56#u8, 67#u8])
    (rentValue : env.rent = .ok (.Ok rent))
    (recorded : reportCheckpoint poolRuntime pool accounts data rent () start = some report) :
    dispatchAt7V sp.host env pool accounts data = dispatchReply report.1 ∧
    dispatchCountedAt sp env pool accounts data start = outc (dispatchReply report.1) report.2 ∧
    report.2 ≤ start + 7 := by
  have compare (last : U8) :
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
        (Array.make 4#usize [65#u8, 83#u8, 56#u8, last]).to_slice = .ok (decide (67#u8 = last)) := by
    rw [AspisRefine.PoolHash3.byte_slice_eq3]
    simp only [Slice.eq_iff, magicBytes, Array.val_to_slice, Array.make_val,
      List.cons.injEq, true_and, and_true]
  have isInit := compare 73#u8
  have isCheckpoint := compare 67#u8
  change _ = Result.ok false at isInit
  change _ = Result.ok true at isCheckpoint
  obtain ⟨sourceRun, countedRun, limit⟩ :=
    reportCheckpoint_exact poolRuntime pool accounts data rent () start report recorded
  refine ⟨?_, ?_, limit⟩
  · unfold dispatchAt7V
    simp only [magicRead, bind_ok, AspisRefine.PoolHash2.full_slice2, isInit, isCheckpoint,
      Bool.false_eq_true, ite_false, ite_true, rentValue,
      core.result.Result.Insts.CoreOpsTry.branch, sourceRun]
    rfl
  · unfold dispatchCountedAt
    simp only [magicRead, lift_ok_bind, AspisRefine.PoolHash2.full_slice2, isInit, isCheckpoint,
      Bool.false_eq_true, ite_false, ite_true, rentValue,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [bind_apply, countedRun]
    unfold dispatchReply
    rcases result_trichotomy report.1 with ⟨value, result⟩ | ⟨error, result⟩ | result
    · rw [result, outc_ok, bind_ok, k_ok, bind_ok]
      rfl
    · rw [result, outc_fail, bind_ok, k_error, bind_fail, outc_fail]
    · rw [result, outc_div, bind_div, bind_div, outc_div]


/-- Retain the AS8C counter across both the checkpoint continuation and
the outer entrypoint. -/
def reportCheckpointAttempt (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (start : Nat) : Option DispatchPrefixReport :=
  (reportCheckpoint poolRuntime pool accounts data rent () start).map fun report =>
    finishBranchReport (dispatchReply report.1) report.2

theorem reportCheckpointAttempt_exact
    (sp : TerminalSpec) (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (start : Nat) (report : DispatchPrefixReport)
    (reached : DispatchReached env data)
    (magic : Slice U8)
    (magicRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := 4#usize } = .ok magic)
    (magicBytes : magic.val = [65#u8, 83#u8, 56#u8, 67#u8])
    (rentValue : env.rent = .ok (.Ok rent))
    (retained : reportCheckpointAttempt pool accounts data rent start = some report) :
    processAt7V sp.host env pool accounts data = report.outcome ∧
      processCountedAt sp env pool accounts data start = outc report.outcome report.charge ∧
      report.charge ≤ start + 7 := by
  unfold reportCheckpointAttempt at retained
  cases planPrefix : reportCheckpoint poolRuntime pool accounts data rent () start with
  | none => simp [planPrefix] at retained
  | some checkpointReport =>
      simp only [planPrefix, Option.map_some, Option.some.injEq] at retained
      subst report
      obtain ⟨source, counted, bound⟩ := dispatchCheckpointPrefix_exact sp env pool accounts data
        rent start checkpointReport magic magicRead magicBytes rentValue planPrefix
      obtain ⟨outerSource, outerCounted⟩ := finishBranchReport_exact sp env pool accounts data
        start checkpointReport.2 (dispatchReply checkpointReport.1) reached source counted
      exact ⟨outerSource, outerCounted, bound⟩

#print axioms reportCheckpointAttempt_exact
#print axioms reportCheckpoint_exact

end AspisE2E.PortH.G1.CheckpointPrefix
