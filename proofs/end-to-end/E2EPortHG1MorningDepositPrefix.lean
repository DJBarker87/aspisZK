import E2EPortHNightInvocationCost

/-! Retain the deposit loader count across the actual post-load continuation. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.DepositPrefix

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisE2E.PoolCostF AspisContracts.CoreSliceIteratorModel

abbrev DepositOutcome (R : Type) := core.result.Result Unit solana_program_error.ProgramError × R

/-- The post-load branch of the frozen deposit handler, with its original
sequence of translated calls. All operations here lift plain results. -/
private def afterLoad {M : Type → Type} [Monad M] [MonadLiftT Result M]
    {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime : R) (inputs : pair_forest.DepositInputsV1) :
    M (DepositOutcome R) := do
  let ai ←
    Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX
  let ai1 ←
    Slice.index_usize accounts
      pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX
  let is_native ← vault.is_native_sol_identity_v1 inputs.master.identity
  let r1 ←
    pair_forest.select_deposit_page_mode_v1 pool accounts ai ai1
      inputs.lane inputs.append.root_sequence is_native
  match r1 with
  | core.result.Result.Ok selected =>
    let (mode, token_start, expected_accounts) := selected
    let r2 ←
      pair_forest.plan_deposit_transfer_v1 pool accounts inputs
        token_start expected_accounts is_native rent
    match r2 with
    | core.result.Result.Ok plan =>
      let (r3, runtime1) ←
        pair_forest.prepare_deposit_writable_page_v1
          rt pool accounts ai ai1 mode
          is_native token_start rent runtime
      match r3 with
      | core.result.Result.Ok prepared =>
        let (writable_page_index, created_page_data_len,
          updated_native_source_lamports) :=
          prepared
        let r4 ←
          pair_forest.adjust_deposit_transfer_plan_v1 plan
            updated_native_source_lamports
        match r4 with
        | core.result.Result.Ok plan1 =>
          let (r5, runtime2) ←
            pair_forest.settle_deposit_transfer_v1
              rt pool runtime1 accounts
              token_start plan1
          match r5 with
          | core.result.Result.Ok _ =>
            let r6 ←
              pair_forest.write_deposit_accounts_v1 accounts
                writable_page_index created_page_data_len mode inputs
            pure (r6, runtime2)
          | core.result.Result.Err _ => pure (r5, runtime2)
        | core.result.Result.Err err =>
          pure (core.result.Result.Err err, runtime1)
      | core.result.Result.Err err =>
        pure (core.result.Result.Err err, runtime1)
    | core.result.Result.Err err => pure (core.result.Result.Err err, runtime)
  | core.result.Result.Err err => pure (core.result.Result.Err err, runtime)

private def KeepsCount {α : Type} (m : CR α) (r : Result α) : Prop :=
  ∀ s, m s = outc r s

private theorem keeps_lift {α : Type} (r : Result α) :
    KeepsCount (monadLift r) r := lift_apply r

private theorem keeps_pure {α : Type} (a : α) :
    KeepsCount (pure a) (.ok a) := by
  intro s
  rw [pure_apply, outc_ok]

private theorem keeps_bind {α β : Type} {m : CR α} {r : Result α}
    {f : α → CR β} {g : α → Result β} (head : KeepsCount m r)
    (tail : ∀ a, KeepsCount (f a) (g a)) : KeepsCount (m >>= f) (r >>= g) := by
  intro s
  rw [bind_apply, head s]
  rcases result_trichotomy r with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl
  · rw [outc_ok, bind_ok, k_ok, bind_tc_ok, tail a s]
  · rw [outc_fail, bind_ok, k_error, bind_tc_fail, outc_fail]
  · rw [outc_div, bind_div, bind_tc_div, outc_div]

private theorem afterLoad_keeps_count {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime : R) (inputs : pair_forest.DepositInputsV1) :
    KeepsCount (afterLoad (M := CR) rt pool accounts rent runtime inputs)
      (afterLoad (M := Result) rt pool accounts rent runtime inputs) := by
  unfold afterLoad
  repeat' first
    | apply keeps_lift
    | apply keeps_pure
    | apply keeps_bind
    | intro _
    | split

structure DepositReport (R : Type) where
  inputs : Option pair_forest.DepositInputsV1
  outcome : Result (DepositOutcome R)
  charge : Nat

/-- Run the counted loader once. Keep its count on a returning rejection
or failure, and also if the actual post-load continuation diverges.
A divergent loader does not supply a count. -/
def runDepositPrefix {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) (start : Nat) :
    Option (DepositReport R) :=
  match (C.pair_forest.load_deposit_inputs_v1 pool accounts data start).match with
  | .ok (.ok (.Ok inputs), charge) =>
      some ⟨some inputs, afterLoad (M := Result) rt pool accounts rent runtime inputs, charge⟩
  | .ok (.ok (.Err err), charge) => some ⟨none, .ok (.Err err, runtime), charge⟩
  | .ok (.error err, charge) => some ⟨none, .fail err, charge⟩
  | _ => none

/-- The report uses the exact frozen loader inputs, outcome, and charged
prefix. When the loader diverges the existing counted mirror has no prefix
information to report. -/
theorem runDepositPrefix_exact
    (view : FieldView2) (proj : FieldProjection2 view)
    {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice Std.U8) (rent : solana_rent.Rent) (runtime : R) (start : Nat)
    (report : DepositReport R)
    (recorded : runDepositPrefix rt pool accounts data rent runtime start = some report) :
    pair_forest.process_pair_forest_deposit_with_runtime_v1 rt pool accounts data rent runtime = report.outcome ∧
    C.pair_forest.process_pair_forest_deposit_with_runtime_v1 rt pool accounts data rent runtime start =
      outc report.outcome report.charge ∧ report.charge ≤ start + 64 ∧
    (∀ inputs, report.inputs = some inputs ↔
      pair_forest.load_deposit_inputs_v1 pool accounts data = .ok (.Ok inputs)) := by
  unfold runDepositPrefix at recorded
  obtain ⟨last, limit, sim⟩ := sim_pair_forest_load_deposit_inputs_v1 view proj pool accounts data start
  rw [sim] at recorded
  rcases result_trichotomy (pair_forest.load_deposit_inputs_v1 pool accounts data) with
    ⟨decoded, loaded⟩ | ⟨err, failed⟩ | diverged
  · cases decoded with
    | Err err =>
        simp only [loaded, outc_ok, Result.match.ok] at recorded
        cases recorded
        refine ⟨?_, ?_, limit, ?_⟩
        · unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
          rw [loaded, Aeneas.Std.bind_ok]
        · unfold C.pair_forest.process_pair_forest_deposit_with_runtime_v1
          rw [bind_apply, sim, loaded, outc_ok, bind_ok, k_ok]
          rfl
        · intro inputs
          rw [loaded]
          constructor
          · intro same
            cases same
          · intro same
            have conflict := Result.ok_injective same
            cases conflict
    | Ok inputs =>
        simp only [loaded, outc_ok, Result.match.ok] at recorded
        cases recorded
        refine ⟨?_, ?_, limit, ?_⟩
        · unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
          rw [loaded, Aeneas.Std.bind_ok]
          rfl
        · unfold C.pair_forest.process_pair_forest_deposit_with_runtime_v1
          rw [bind_apply, sim, loaded, outc_ok, bind_ok, k_ok]
          exact afterLoad_keeps_count rt pool accounts rent runtime inputs last
        · intro x
          rw [loaded]
          constructor
          · intro same
            rw [Option.some.inj same]
          · intro same
            have inner := Result.ok_injective same
            cases inner
            rfl
  · simp only [failed, outc_fail, Result.match.ok] at recorded
    cases recorded
    refine ⟨?_, ?_, limit, ?_⟩
    · unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
      rw [failed, Aeneas.Std.bind_fail]
    · unfold C.pair_forest.process_pair_forest_deposit_with_runtime_v1
      rw [bind_apply, sim, failed, outc_fail, bind_ok, k_error]
      exact (outc_fail err last).symm
    · intro x
      rw [failed]
      constructor
      · intro same
        cases same
      · intro same
        have conflict := congrArg Result.match same
        simp at conflict
  · simp only [diverged, outc_div, Result.match.div] at recorded
    cases recorded

abbrev DepositLoad := core.result.Result pair_forest.DepositInputsV1 solana_program_error.ProgramError

/-- Apply the emitted deposit continuation to the recorded loader result.
The charge is retained even when either stage diverges. -/
def finishLoadReport {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime : R) (loaded : Result DepositLoad × Nat) :
    DepositReport R :=
  match loaded.1.match with
  | .ok (.Ok inputs) =>
      ⟨some inputs, afterLoad (M := Result) rt pool accounts rent runtime inputs, loaded.2⟩
  | .ok (.Err err) => ⟨none, .ok (.Err err, runtime), loaded.2⟩
  | .vis (.fail err) _ => ⟨none, .fail err, loaded.2⟩
  | .div => ⟨none, .div, loaded.2⟩

theorem finishLoadReport_exact {R : Type} (rt : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime : R) (start : Nat)
    (loaded : Result DepositLoad × Nat)
    (original : pair_forest.load_deposit_inputs_v1 pool accounts data = loaded.1)
    (counted : C.pair_forest.load_deposit_inputs_v1 pool accounts data start = outc loaded.1 loaded.2) :
    let report := finishLoadReport rt pool accounts rent runtime loaded
    pair_forest.process_pair_forest_deposit_with_runtime_v1 rt pool accounts data rent runtime = report.outcome ∧
      C.pair_forest.process_pair_forest_deposit_with_runtime_v1 rt pool accounts data rent runtime start =
        outc report.outcome loaded.2 ∧ report.charge = loaded.2 := by
  obtain ⟨result, charge⟩ := loaded
  change pair_forest.load_deposit_inputs_v1 pool accounts data = result at original
  change C.pair_forest.load_deposit_inputs_v1 pool accounts data start = outc result charge at counted
  rcases result_trichotomy result with ⟨answer, rfl⟩ | ⟨err, rfl⟩ | rfl
  · cases answer with
    | Err err =>
        refine ⟨?_, ?_, rfl⟩
        · unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
          rw [original, Aeneas.Std.bind_ok]
          rfl
        · unfold C.pair_forest.process_pair_forest_deposit_with_runtime_v1
          rw [bind_apply, counted, outc_ok, bind_ok, k_ok]
          rfl
    | Ok inputs =>
        refine ⟨?_, ?_, rfl⟩
        · unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
          rw [original, Aeneas.Std.bind_ok]
          rfl
        · unfold C.pair_forest.process_pair_forest_deposit_with_runtime_v1
          rw [bind_apply, counted, outc_ok, bind_ok, k_ok]
          exact afterLoad_keeps_count rt pool accounts rent runtime inputs charge
  · refine ⟨?_, ?_, rfl⟩
    · unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
      rw [original, Aeneas.Std.bind_fail]
      rfl
    · unfold C.pair_forest.process_pair_forest_deposit_with_runtime_v1
      rw [bind_apply, counted, outc_fail, bind_ok, k_error]
      exact (outc_fail err charge).symm
  · refine ⟨?_, ?_, rfl⟩
    · unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
      rw [original, Aeneas.Std.bind_div]
      rfl
    · unfold C.pair_forest.process_pair_forest_deposit_with_runtime_v1
      rw [bind_apply, counted, outc_div, bind_div]
      exact (outc_div charge).symm

#print axioms finishLoadReport_exact

open AspisE2E.OracleRow AspisE2E.PoolCostF.PortS
open AspisE2E.PortH.Night.Cost AspisRefine.Pool.InvocationEnv7

private abbrev poolRuntime :=
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

private def dispatchReply (outcome : Result (DepositOutcome Unit)) :
    Result (core.result.Result (core.result.Result Unit solana_program_error.ProgramError)
      solana_program_error.ProgramError) :=
  Aeneas.Std.bind outcome fun result => .ok (.Ok result.1)

/-- On the original AS8D dispatch branch, the prefix report survives a
failure or divergence after any returning load. The branch decisions
and rent result are the exact dispatcher operations. -/
theorem dispatchDepositPrefix_exact
    (view : FieldView2) (proj : FieldProjection2 view)
    (sp : TerminalSpec) (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice Std.U8)
    (rent : solana_rent.Rent) (start : Nat) (report : DepositReport Unit)
    (magic : Slice Std.U8)
    (magicRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := 4#usize } = .ok magic)
    (magicBytes : magic.val = [65#u8, 83#u8, 56#u8, 68#u8])
    (rentValue : env.rent = .ok (.Ok rent))
    (recorded : runDepositPrefix poolRuntime pool accounts data rent () start = some report) :
    dispatchAt7V sp.host env pool accounts data = dispatchReply report.outcome ∧
    dispatchCountedAt sp env pool accounts data start = outc (dispatchReply report.outcome) report.charge ∧
    report.charge ≤ start + 64 := by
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
  obtain ⟨sourceRun, countedRun, limit, _⟩ :=
    runDepositPrefix_exact view proj poolRuntime pool accounts data rent () start report recorded
  refine ⟨?_, ?_, limit⟩
  · unfold dispatchAt7V
    simp only [magicRead, bind_ok, AspisRefine.PoolHash2.full_slice2, isInit, isCheckpoint,
      isDeposit, Bool.false_eq_true, ite_false, ite_true, rentValue,
      core.result.Result.Insts.CoreOpsTry.branch, sourceRun]
    rfl
  · unfold dispatchCountedAt
    simp only [magicRead, lift_ok_bind, AspisRefine.PoolHash2.full_slice2, isInit, isCheckpoint,
      isDeposit, Bool.false_eq_true, ite_false, ite_true, rentValue,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [bind_apply, countedRun]
    unfold dispatchReply
    rcases result_trichotomy report.outcome with ⟨value, result⟩ | ⟨error, result⟩ | result
    · rw [result, outc_ok, bind_ok, k_ok, bind_ok]
      rfl
    · rw [result, outc_fail, bind_ok, k_error, bind_fail, outc_fail]
    · rw [result, outc_div, bind_div, bind_div, outc_div]

#print axioms dispatchDepositPrefix_exact
#print axioms runDepositPrefix_exact

end AspisE2E.PortH.G1.DepositPrefix
