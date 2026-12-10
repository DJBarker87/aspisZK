import PoolDoubleSpendSeq4

/-!
Fifth–Seventh pass (`gm-dsinv5` / `gm-dsinv6` / `gm-dsinv7`) non-vacuity and
changing-state / per-invocation consistency witnesses for
`AspisSequenceInvariants.PoolSeq4.pool_sequence_no_double_spend` and
`AspisSequenceInvariants.PoolSeq4.same_tx_double_spend_aborts`.

What this module proves (zero `sorry`, zero new axioms, zero `native_decide`):
1. `pool_sequence_no_double_spend_nonvacuous`:
   Pre-allocated marker (`created = none`) witness satisfying **EVERY**
   hypothesis of `PoolSeq4.pool_sequence_no_double_spend` with
   `committedNullifiers pool ts = [n] ≠ []`.
2. `pool_sequence_no_double_spend_nonvacuous_any`:
   Covers BOTH `created = none` and `created = some sz` (fresh marker creation).
3. `pool_sequence_no_double_spend_nonvacuous_native` &
   `pool_sequence_no_double_spend_instantiated_native` (`gm-dsinv6`):
   Dedicated **Native-SOL terminal withdrawal** non-vacuity witness with
   `Entry32.TRANSFER_LAMPORTS va da wplan.amount (.Ok ()) ∈ log` and
   `committedNullifiers pool ts = [n] ≠ []`.
4. `same_tx_double_spend_aborts_nonvacuous` & `same_tx_double_spend_aborts_instantiated`:
   2-root duplicate-nullifier transaction witness for `same_tx_double_spend_aborts`.
5. `carried_borrow_changing_state_consistent`:
   Changing-state consistency of `PoolBorrowCarried` + per-root `EntryData`.
6. `pool_sequence_no_double_spend_nonvacuous_f4_nested` &
   `pool_sequence_no_double_spend_instantiated_f4_nested` (`gm-dsinv7`, Task 3):
   2-transaction sequence `ts = ts1 ++ [t2]` containing BOTH a committed
   top-level Pool terminal root (`committedNullifiers pool ts = [n] ≠ []`,
   `stackHeight = top`) AND a committed non-Pool root that ACTUALLY attempts a
   nested Pool CPI (`eNested`, `ixNested.program_id = pool`, `success = false`,
   per-invocation `envNested.stackHeight = .ok nestedHeight ≠ top`,
   `NestedPoolGate7` triggered non-vacuously), satisfying EVERY hypothesis of
   `pool_sequence_no_double_spend`, plus direct instantiation.
7. `pass6_constant_stack_height_clash` & `multi_slot_clock_rent_consistent7`
   (`gm-dsinv7`):
   Direct refutation of Pass 6's 0-arg `runtime_stack_height_v1` / `Clock.get` /
   `Rent.get` constants on F4 and multi-slot/multi-rent sequences, contrasted
   with `InvocationSyscalls7`.
-/

set_option autoImplicit false
noncomputable section

namespace AspisSequenceInvariants.NonVacuity5

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.State AspisRefine.State.RawMarker8 AspisRefine.State.MarkerSize32
open AspisRefine.State.MarkerFold33 AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.State.Fold8
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig.Write6 AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix43
open AspisSequenceInvariants.PoolSeq58 AspisSequenceInvariants.PoolSeq58V2
open AspisSequenceInvariants.PoolPreserve58 AspisSequenceInvariants.PoolSeq58V3
open AspisSequenceInvariants.CarriedBorrow AspisSequenceInvariants.NativeBounds32
open AspisSequenceInvariants.DispatchInit6 AspisSequenceInvariants.PoolSeq4
open AspisSequenceInvariants.Multi

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Concrete Constructive Runtime Interpretations -/

/-- Concrete `WriteDataPostState` satisfying BOTH adopted `poolWriteData` and
adopted `poolFrame12` unconditionally for all `before : PhysicalAccountState`. -/
def concreteWritePost : WriteDataPostState := fun account start stop bytes before key =>
  if key = account.key then
    let cur := (before key).copied_data.deref.val
    let next := cur.take start.val ++ bytes.val ++ cur.drop stop.val
    if h : next.length ≤ Usize.max then
      { before key with copied_data := ⟨Slice.from next h⟩ }
    else
      before key
  else
    before key

theorem concreteWritePost_writeBoundary :
    AspisContracts.AccountWriteBoundary.poolWriteData concreteWritePost := by
  intro account start stop bytes before hLo hWidth hHi _
  have hLenEq :
      ((before account.key).copied_data.deref.val.take start.val ++ bytes.val ++
        (before account.key).copied_data.deref.val.drop stop.val).length =
      (before account.key).copied_data.deref.val.length := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  have hBound :
      ((before account.key).copied_data.deref.val.take start.val ++ bytes.val ++
        (before account.key).copied_data.deref.val.drop stop.val).length ≤ Usize.max := by
    rw [hLenEq]
    exact (before account.key).copied_data.deref.property
  dsimp only [concreteWritePost]
  simp only [↓reduceIte, hBound, ↓reduceDIte]
  refine ⟨trivial, trivial, ?_, ?_⟩
  · simp [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val]
  · intro key hNe
    simp [hNe]

theorem concreteWritePost_writeFrame :
    AspisContracts.AccountWriteBoundary.poolFrame12 concreteWritePost := by
  intro account start stop bytes before key hNe
  simp [concreteWritePost, Ne.symm hNe]

/-- Identity `InvocationPostState` (satisfies `poolInvokeUnsignedFrame`,
`poolInvokeFrame`, and `PoolCpiOwnerWriteRow` unconditionally). -/
def idInvokePost : InvocationPostState := fun _ _ before => before

/-- Identity `SignedInvocationPostState` (satisfies `poolInvokeSignedFrame`,
`copyOneFrame`, `poolFrame`, and `PoolCpiOwnerWriteRow` unconditionally). -/
def idSignedPost : SignedInvocationPostState := fun _ _ _ before => before

theorem concrete_verifierBoundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (fun _ _ _ => True)
        (fun ix infos _ => account_write.invoke_for_return_data_v1 ix infos)) := by
  intro ix infos
  unfold verifierInvocation
  dsimp only
  trans (Bind.bind (account_write.invoke_for_return_data_v1 ix infos) Pure.pure)
  · exact (bind_pure _).symm
  · congr 1
    funext r
    cases r with
    | Err e => rfl
    | Ok d =>
      simp only [Pure.pure]
      split
      · rfl
      · rename_i hF; exact False.elim (hF trivial)

/-- Concrete physical entry state reconstructing every account in `infos` from
its `AccountInfo.owner`, `cellLamports a.lamports`, and `cellBytes a.data`. -/
def witnessEntry (infos : Slice solana_account_info.AccountInfo)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) :
    PhysicalAccountState := fun key =>
  if h : ∃ i a, Slice.index_usize infos i = .ok a ∧ a.key = key then
    let a := Classical.choose (Classical.choose_spec h)
    { copied_owner := a.owner
      copied_lamports := cellLamports a.lamports
      copied_data := ⟨cellBytes a.data⟩ }
  else
    base

private theorem witnessEntry_at
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (infos : Slice solana_account_info.AccountInfo)
    (hUnique : processor.require_unique_accounts infos = .ok (.Ok ()))
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (base : account_write.AccountCopyV1)
    (i : Usize) (a : solana_account_info.AccountInfo)
    (ha : Slice.index_usize infos i = .ok a) :
    witnessEntry infos cellBytes cellLamports base a.key =
      { copied_owner := a.owner
        copied_lamports := cellLamports a.lamports
        copied_data := ⟨cellBytes a.data⟩ } := by
  unfold witnessEntry
  have hex : ∃ j b, Slice.index_usize infos j = .ok b ∧ b.key = a.key := ⟨i, a, ha, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hSpec := Classical.choose_spec (Classical.choose_spec hex)
  have hIdxEq : Classical.choose hex = i := by
    by_contra hNe
    exact unique_accounts_disjoint eqRow infos hUnique (Classical.choose hex) i
      (Classical.choose (Classical.choose_spec hex)) a hNe hSpec.1 ha hSpec.2
  have hAccEq : Classical.choose (Classical.choose_spec hex) = a := by
    have h1 : Slice.index_usize infos i = .ok (Classical.choose (Classical.choose_spec hex)) := by
      have hSpec1 := hSpec.1
      rw [← hIdxEq]
      exact hSpec1
    exact Result.ok_injective (h1.symm.trans ha)
  rw [hAccEq]

private def emptyAccountCopy (owner : solana_pubkey.Pubkey) : account_write.AccountCopyV1 :=
  { copied_owner := owner
    copied_lamports := 0#u64
    copied_data := ⟨Slice.from [] (by simp [Usize.max])⟩ }

private theorem payment_nullifier_exists
    (p : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1) :
    ∃ n, aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier p = .ok n := by
  cases p with
  | PrivateTransfer q => exact ⟨q.nullifier, rfl⟩
  | Withdrawal q => exact ⟨q.nullifier, rfl⟩

/-- Extract `processTraceAt7` log, `clock`, `rent`, `run32`, and terminal stages from a
successful per-invocation entrypoint call `processAt7 env` on a terminal instruction
(`load_terminal_inputs_v1` succeeds). Rules out `initialize`, `checkpoint`, and `deposit`
via `processTraceAt7_cases` + disjointness theorems. -/
private theorem processAt7_terminal_unique_and_stages
    {pool : solana_pubkey.Pubkey}
    (env : InvocationSyscalls7)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    {ix : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo}
    {inputs0 : pair_forest.TerminalInputsV1}
    (hProg : ix.program_id = pool)
    (hLoad0 : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs0))
    (hProc : processAt7 env pool infos ix.data.slice = .ok (.Ok ())) :
    ∃ (out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
      (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (ready : nullifier.PlannedPairForestNullifierMarkerV1)
      (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
      (created : Option Usize) (r1 : processor.SolanaPoolCpiRuntimeV1)
      (pre : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
      (n : NullifierWords),
      env.rent = .ok (.Ok rent) ∧
      processTraceAt7 env pool infos ix.data.slice [] = .ok (.Ok (), out) ∧
      run32 solana pool infos ix.data.slice clock.slot rent () [] = .ok ((.Ok (), ()), out) ∧
      pair_forest.prepare_terminal_marker_v1 (logged solana) pool infos inputs0 rent ((), []) =
        .ok (.Ok (layout, ready, plan, feePlan, created), (r1, pre)) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs0.request.public = .ok n ∧
      processor.require_unique_accounts infos = .ok (.Ok ()) := by
  obtain ⟨n, hNull⟩ := payment_nullifier_exists inputs0.request.public
  let s0 : PhysicalAccountState := fun _ => emptyAccountCopy pool
  have hRootSome : rootNullifier pool (.call ix infos [] s0 s0 true (.atom s0 s0)) = some n :=
    rootNullifier_of_call hProg hLoad0 hNull
  obtain ⟨out, hTr⟩ := processAt7_success_logged env pool infos ix.data.slice hProc
  cases processTraceAt7_cases env pool infos ix.data.slice out hTr with
  | init rent _ _ _ _ hInit =>
    exfalso
    have hNone := initialize_rootNullifier_none (sg := []) (b := s0) (a := s0) (s := true)
      (body := .atom s0 s0) hInit
    rw [hNone] at hRootSome; cases hRootSome
  | checkpoint rent _ _ _ _ hChk =>
    exfalso
    have hNone := checkpoint_rootNullifier_none (sg := []) (b := s0) (a := s0) (s := true)
      (body := .atom s0 s0) cellBytes hBorrowCarried hChk
    rw [hNone] at hRootSome; cases hRootSome
  | deposit rent _ _ _ _ hDep =>
    exfalso
    have hNone := deposit_rootNullifier_none (sg := []) (b := s0) (a := s0) (s := true)
      (body := .atom s0 s0) hDep
    rw [hNone] at hRootSome; cases hRootSome
  | terminal clock rent _ hRent hRun32 _ =>
    obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, _, _, _, _, _,
      l1, _, _, _, hLoad, hp32, _⟩ :=
      run32_stages solana pool infos ix.data.slice clock.slot rent () () out hRun32
    have hInEq : inputs = inputs0 :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoad.symm.trans hLoad0))
    subst inputs
    obtain ⟨l1_30, hp30, _⟩ := liftTrace30_inv _ [] l1 _ hp32
    unfold prepareTrace at hp30
    obtain ⟨pre, hprep, _⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
    obtain ⟨is_native', _, hLayout⟩ :=
      prepare_layout_call (logged solana) pool infos inputs0 rent ((), []) (r1, pre)
        layout ready plan feePlan created hprep
    obtain ⟨hunique, _, _, _, _⟩ :=
      spend_layout_checks pool infos inputs0.lane inputs0.withdrawal inputs0.has_fee is_native' inputs0.hints layout hLayout
    exact ⟨out, clock, rent, layout, ready, plan, feePlan, created, r1, pre, n,
      hRent, hTr, hRun32, hprep, hNull, hunique⟩

private theorem process_instruction_terminal_unique_and_stages
    {pool : solana_pubkey.Pubkey}
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    {ix : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo}
    {inputs0 : pair_forest.TerminalInputsV1}
    (hProg : ix.program_id = pool)
    (hLoad0 : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs0))
    (hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ())) :
    ∃ (out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
      (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (ready : nullifier.PlannedPairForestNullifierMarkerV1)
      (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
      (created : Option Usize) (r1 : processor.SolanaPoolCpiRuntimeV1)
      (pre : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
      (n : NullifierWords),
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      processTrace32 pool infos ix.data.slice [] = .ok (.Ok (), out) ∧
      run32 solana pool infos ix.data.slice clock.slot rent () [] = .ok ((.Ok (), ()), out) ∧
      pair_forest.prepare_terminal_marker_v1 (logged solana) pool infos inputs0 rent ((), []) =
        .ok (.Ok (layout, ready, plan, feePlan, created), (r1, pre)) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs0.request.public = .ok n ∧
      processor.require_unique_accounts infos = .ok (.Ok ()) :=
  processAt7_terminal_unique_and_stages frozenSyscalls7 cellBytes hBorrowCarried hProg hLoad0 hProc

private theorem classify_create_owner_ne_pool
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (h : nullifier.classify_nullifier_marker_account_v1 pool account =
      .ok (.Ok .CreateOrAllocateSystemOwned)) :
    account.owner ≠ pool := by
  intro hOwn
  unfold nullifier.classify_nullifier_marker_account_v1 at h
  rw [eqRow account.owner pool] at h
  simp only [hOwn, decide_true] at h
  accepted_steps h
  all_goals simp_all

private theorem plan_marker_classifier_eq
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1)
    (h : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program account payload =
      .ok (.Ok planned)) :
    nullifier.classify_nullifier_marker_account_v1 program account = .ok (.Ok planned.preparation) := by
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at h
  accepted_steps h
  all_goals
    have hp := core.result.Result.Ok.inj (Result.ok_injective h)
    subst hp
    dsimp only
    have hC := ‹nullifier.classify_nullifier_marker_account_v1 program account = .ok _›
    have hB := ‹core.result.Result.Insts.CoreOpsTry.branch
      (‹core.result.Result nullifier.NullifierMarkerPreparationV1 solana_program_error.ProgramError›) =
      .ok (core.ops.control_flow.ControlFlow.Continue _)›
    cases hRes : ‹core.result.Result nullifier.NullifierMarkerPreparationV1 solana_program_error.ProgramError› with
    | Err _ => rw [hRes] at hB; simp [core.result.Result.Insts.CoreOpsTry.branch] at hB
    | Ok prep =>
      rw [hRes] at hB hC
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq,
        core.ops.control_flow.ControlFlow.Continue.injEq] at hB
      subst hB
      exact hC

private theorem created_some_planned_prep {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (program : solana_pubkey.Pubkey)
    (master markerAccount payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (sz : Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program master seeds
      markerAccount payer system planned rent = .ok (.Ok (marker, some sz), runtimeOut)) :
    planned.preparation = .CreateOrAllocateSystemOwned := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at h
  obtain ⟨prep, hprep, h⟩ := bind_ok_inv _ _ _ h
  have hpEq : prep = planned.preparation := Result.ok_injective hprep.symm
  subst hpEq
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true =>
    cases hpp : planned.preparation with
    | CreateOrAllocateSystemOwned => rfl
    | PopulateProgramOwnedZeroed =>
      rw [hpp] at hb
      simp [nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1.eq,
        nullifier.NullifierMarkerPreparationV1.read_discriminant] at hb
  | false =>
    exfalso
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨result, _, h⟩ := bind_ok_inv _ _ _ h
    cases result with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
      have h1 : r = core.result.Result.Ok (marker, some sz) := congrArg Prod.fst (Result.ok_injective h)
      subst h1
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr
      obtain ⟨_, _, hr⟩ := bind_ok_inv _ _ _ hr
      cases Result.ok_injective hr
    | Ok p =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨b1, _, h⟩ := bind_ok_inv _ _ _ h
      cases b1 with
      | true =>
        simp only [ite_true] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        cases congrArg Prod.fst (Result.ok_injective h)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨b2, _, h⟩ := bind_ok_inv _ _ _ h
        cases b2 with
        | true =>
          simp only [ite_true] at h
          have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
          cases he
        | false =>
          simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          cases congrArg Prod.fst (Result.ok_injective h)

private theorem prepare_created_some_plan_and_make {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout, marker, plan, feePlan, created), runtimeOut)) :
    ∃ master ma payer sys planned payload,
      Slice.index_usize accounts layout.marker_index = .ok ma ∧
      nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program ma payload = .ok (.Ok planned) ∧
      processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program master (terminalMarkerSeeds inputs)
        ma payer sys planned rent = .ok (.Ok (marker, created), runtimeOut) := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  simp only [core.convert.FromSame, Aeneas.Std.lift, bind_ok] at h
  layout_steps h
  all_goals
    first
    | (have hp := Result.ok_injective h
       have he := core.result.Result.Ok.inj (congrArg Prod.fst hp)
       have hr := congrArg Prod.snd hp
       cases he
       cases hr
       cases ‹core.result.Result (nullifier.PlannedPairForestNullifierMarkerV1 × Option Usize)
         solana_program_error.ProgramError × R› with
       | mk xr xrt =>
         cases xr with
         | Err e =>
           dsimp only at *
           simp only [Result.ok.injEq, reduceCtorEq] at *
         | Ok a =>
           have ha := core.ops.control_flow.ControlFlow.Continue.inj
             (Result.ok_injective ‹Result.ok (core.ops.control_flow.ControlFlow.Continue a) = _›)
           cases ha
           exact ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption⟩)
    | (simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        core.convert.FromSame,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
       obtain ⟨h1, -⟩ := h; subst h1
       have hb := ‹Aeneas.Std.bind _ (fun v => Result.ok (core.result.Result.Err v)) = _›
       simp only [bind_ok, Result.ok.injEq, reduceCtorEq] at hb)

private theorem prepare_created_some_owner_ne_pool {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (sz : Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout, marker, plan, feePlan, some sz), runtimeOut)) :
    ∃ ma, Slice.index_usize accounts layout.marker_index = .ok ma ∧ ma.owner ≠ program := by
  obtain ⟨master, ma, payer, sys, planned, payload, hma, hPlan, hMake⟩ :=
    prepare_created_some_plan_and_make inst program accounts inputs rent runtime runtimeOut
      layout marker plan feePlan (some sz) h
  have hPrep := created_some_planned_prep inst runtime runtimeOut program master ma payer sys
    (terminalMarkerSeeds inputs) planned marker rent sz hMake
  have hClass := plan_marker_classifier_eq program ma payload planned hPlan
  rw [hPrep] at hClass
  exact ⟨ma, hma, classify_create_owner_ne_pool eqRow program ma hClass⟩

/-! ## 2. Full Non-Vacuity of `pool_sequence_no_double_spend` -/

/-- **NON-VACUITY (Pre-Allocated Marker Branch `created = none`)**:
Given deployment constants, pure SDK/codec rows, adopted `PoolBorrowCarried`,
adopted `PoolLamportsCarried`, and a single successful real entrypoint run
`processor.process_instruction pool infos ix.data.slice = .ok (.Ok ())` on a
terminal request (`created = none`), there exist concrete runtime interpretations
(including adopted `concreteTransferLamportsPost`) and a concrete 1-transaction
sequence `ts = [t]` satisfying **EVERY** hypothesis of
`PoolSeq4.pool_sequence_no_double_spend` with **`committedNullifiers pool ts = [n] ≠ []`**. -/
theorem pool_sequence_no_double_spend_nonvacuous
    (pool master token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hCodecBridge : PoolVerifierCodecBridge)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    -- One successful real entrypoint Pool terminal call (pre-allocated marker, `created = none`):
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (inputs0 : pair_forest.TerminalInputsV1)
    (hProg : ix.program_id = pool)
    (hLoad0 : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs0))
    (hMaster : ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master)
    (hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ()))
    (hNoCreate : ∀ rent inputs layout ready plan feePlan created r1 pre,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
      pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
      pair_forest.prepare_terminal_marker_v1 (logged solana) pool infos inputs rent ((), []) =
        .ok (.Ok (layout, ready, plan, feePlan, created), (r1, pre)) →
      created = none) :
    ∃ (ts : List ObservedTransaction13)
      (before after : PhysicalAccountState)
      (createExecute : SignedCopyOneSemantics)
      (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
      (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
      (verifier : InvocationPostState)
      (execute : SignedCopyTwoSemantics)
      (writePost : WriteDataPostState)
      (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState),
      Transactions13 ts before after ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute ∧
      AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned ∧
      AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed ∧
      AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
        (verifierInvocation VerifierAccepts response) ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame
        (verifierInvocation VerifierAccepts response) verifier ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute ∧
      AspisContracts.RuntimeCpi.poolFrame execute signed ∧
      AspisContracts.AccountWriteBoundary.poolWriteData writePost ∧
      AspisContracts.AccountWriteBoundary.poolFrame12 writePost ∧
      AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost ∧
      PoolCpiOwnerWriteRow pool unsigned signed verifier ∧
      (∀ t ∈ ts, TxClassDS4 pool master cellBytes cellLamports createExecute
        unsigned signed verifier writePost lamportPost t) ∧
      (∃ n, PoolSeq4.committedNullifiers pool ts = [n]) ∧
      PoolSeq4.committedNullifiers pool ts ≠ [] := by
  obtain ⟨out, clock, rent, layout, ready, plan, feePlan, created, r1, pre, n,
    hRent, hTr, hRun32, hPrep, hNull, hUnique⟩ :=
    process_instruction_terminal_unique_and_stages cellBytes hBorrowCarried hProg hLoad0 hProc
  let createExecute : SignedCopyOneSemantics := account_write.invoke_signed_copy_v1
  let unsigned : InvocationPostState := idInvokePost
  let signed : SignedInvocationPostState := idSignedPost
  let VerifierAccepts : VerifierAcceptance := fun _ _ _ => True
  let response : InvocationSemantics := fun ix' infos' _ => account_write.invoke_for_return_data_v1 ix' infos'
  let verifier : InvocationPostState := idInvokePost
  let execute : SignedCopyTwoSemantics := account_write.invoke_signed_copy_two_v1
  let writePost : WriteDataPostState := concreteWritePost
  let lamportPost : AspisRefine.NativeSol.TransferLamportsPostState := AspisContracts.concreteTransferLamportsPost
  let before : PhysicalAccountState := witnessEntry infos cellBytes cellLamports (emptyAccountCopy system)
  let after : PhysicalAccountState := fold32 unsigned signed verifier writePost lamportPost before out
  let e : Execution21 := .call ix infos [] before after true (.atom before after)
  let tx : Transaction21 :=
    { instructions := [e], before := before, entry := before, tentative := after,
      rolledBack := before, committed := true }
  let t : ObservedTransaction13 := (tx, [])
  let ts : List ObservedTransaction13 := [t]
  have hEO : EntryOwner8 infos e.pre := by
    intro i a ha
    have hAt := witnessEntry_at eqRow infos hUnique cellBytes cellLamports (emptyAccountCopy system) i a ha
    change a.owner = (witnessEntry infos cellBytes cellLamports (emptyAccountCopy system) a.key).copied_owner
    rw [hAt]
  have hED : AspisContracts.EntryData cellBytes infos e := by
    intro i a ha
    have hAt := witnessEntry_at eqRow infos hUnique cellBytes cellLamports (emptyAccountCopy system) i a ha
    change cellBytes a.data = (witnessEntry infos cellBytes cellLamports (emptyAccountCopy system) a.key).copied_data.deref
    rw [hAt]
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hEL : AspisContracts.EntryLamports cellLamports infos e := by
    intro i a ha
    have hAt := witnessEntry_at eqRow infos hUnique cellBytes cellLamports (emptyAccountCopy system) i a ha
    change cellLamports a.lamports = (witnessEntry infos cellBytes cellLamports (emptyAccountCopy system) a.key).copied_lamports
    rw [hAt]
  have hCreateVis : ∀ rent', solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent') →
      TerminalCreationCopyVisible createExecute unsigned signed verifier writePost
        e.pre pool infos ix.data.slice rent' () := by
    intro rent' hRent' inputs' layout' ready' plan' feePlan' n' r1' pre' _ _ _ _ _ _ _ _ _ hLoad' hPrep' _ _ _
    have hNone := hNoCreate rent' inputs' layout' ready' plan' feePlan' (some n') r1' pre' hRent' hLoad' hPrep'
    cases hNone
  have hFaith : AspisContracts.RuntimeFaithfulPool33 frozenSyscalls7 pool infos ix.data.slice
      unsigned signed verifier writePost lamportPost e :=
    pool_satisfier33 frozenSyscalls7 pool infos ix.data.slice
      unsigned signed verifier writePost lamportPost before out ix [] hTr
  have hRootClass : RootClassDS4 pool master cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost e :=
    RootClassDS4.poolRoot (PoolRootEntrypoint7.mk ix infos [] before after true (.atom before after)
      frozenSyscalls7 rfl hProg hEO hED hEL hCreateVis (fun _ => hMaster) hProc hFaith)
  have hTxClass : TxClassDS4 pool master cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t := by
    refine TxClassDS4.committed system rfl ⟨systemId, fun _ => ⟨rfl, Or.inl rfl⟩⟩
      (Thread21.cons e [] before after rfl (Thread21.nil after)) ?_ ?_
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact rfl
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact hRootClass
  have hRootN : rootNullifier pool e = some n := rootNullifier_of_call hProg hLoad0 hNull
  have hCommNull : PoolSeq4.committedNullifiers pool ts = [n] := by
    simp [PoolSeq4.committedNullifiers, committedNullifiersMulti, rootsNullifiers, ts, t, tx, hRootN]
  refine ⟨ts, before, after, createExecute, unsigned, signed, VerifierAccepts, response,
    verifier, execute, writePost, lamportPost,
    ⟨rfl, rfl⟩,
    fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ => rfl,
    concrete_verifierBoundary,
    fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ => rfl,
    concreteWritePost_writeBoundary,
    concreteWritePost_writeFrame,
    AspisContracts.transferLamportsPoolFnV2_satisfier,
    fun _ _ _ _ _ => ⟨fun _ => ⟨rfl, rfl, Nat.le_refl _⟩,
      fun _ _ => ⟨rfl, rfl, Nat.le_refl _⟩, fun _ => ⟨rfl, rfl, Nat.le_refl _⟩⟩,
    fun t' ht' => (List.mem_singleton.mp ht') ▸ hTxClass,
    ⟨n, hCommNull⟩,
    by rw [hCommNull]; exact List.cons_ne_nil _ _⟩

/-- **NON-VACUITY (BOTH `created = none` AND Fresh Marker Creation `created = some sz`)**:
Covers EVERY successful terminal Pool entrypoint run (SPL Token OR Native SOL,
pre-allocated OR fresh marker creation), yielding `committedNullifiers pool ts = [n] ≠ []`. -/
theorem pool_sequence_no_double_spend_nonvacuous_any
    (pool master token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hCodecBridge : PoolVerifierCodecBridge)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (inputs0 : pair_forest.TerminalInputsV1)
    (hProg : ix.program_id = pool)
    (hLoad0 : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs0))
    (hMaster : ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master)
    (hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ()))
    -- Real Solana System builder property: the newly created/assigned marker account is writable:
    (hMarkerWritableInCreate :
      ∀ (payer account base : solana_pubkey.Pubkey) (seed : Str) (amount size : U64)
        (owner : solana_pubkey.Pubkey) (ci : solana_instruction.Instruction),
        solana_system_interface.instruction.create_account_with_seed payer account base seed amount size owner = .ok ci →
        instructionWritable ci account)
    (hMarkerWritableInAssign :
      ∀ (account base : solana_pubkey.Pubkey) (seed : Str)
        (owner : solana_pubkey.Pubkey) (ai : solana_instruction.Instruction),
        solana_system_interface.instruction.assign_with_seed account base seed owner = .ok ai →
        instructionWritable ai account) :
    ∃ (ts : List ObservedTransaction13)
      (before after : PhysicalAccountState)
      (createExecute : SignedCopyOneSemantics)
      (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
      (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
      (verifier : InvocationPostState)
      (execute : SignedCopyTwoSemantics)
      (writePost : WriteDataPostState)
      (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState),
      Transactions13 ts before after ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute ∧
      AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned ∧
      AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed ∧
      AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
        (verifierInvocation VerifierAccepts response) ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame
        (verifierInvocation VerifierAccepts response) verifier ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute ∧
      AspisContracts.RuntimeCpi.poolFrame execute signed ∧
      AspisContracts.AccountWriteBoundary.poolWriteData writePost ∧
      AspisContracts.AccountWriteBoundary.poolFrame12 writePost ∧
      AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost ∧
      PoolCpiOwnerWriteRow pool unsigned signed verifier ∧
      (∀ t ∈ ts, TxClassDS4 pool master cellBytes cellLamports createExecute
        unsigned signed verifier writePost lamportPost t) ∧
      (∃ n, PoolSeq4.committedNullifiers pool ts = [n]) ∧
      PoolSeq4.committedNullifiers pool ts ≠ [] := by
  obtain ⟨out, clock, rent, layout, ready, plan, feePlan, created, r1, pre, n,
    hRent, hTr, hRun32, hPrep, hNull, hUnique⟩ :=
    process_instruction_terminal_unique_and_stages cellBytes hBorrowCarried hProg hLoad0 hProc
  cases hc : created with
  | none =>
    subst hc
    exact pool_sequence_no_double_spend_nonvacuous pool master token system systemId tokenId
      hPoolNeSys hPoolNeTok hCodecBridge eqRow bytesRow clone metas builders createMeta
      allocateMeta assignMeta transferMeta cellBytes hBorrowCarried cellLamports hLamportsCarried
      ix infos inputs0 hProg hLoad0 hMaster hProc (by
        intro rent' inputs' layout' ready' plan' feePlan' created' r1' pre' hRent' hL' hP'
        have hRentEq : rent' = rent :=
          core.result.Result.Ok.inj (Result.ok_injective (hRent'.symm.trans hRent))
        subst rent'
        have hInEq : inputs' = inputs0 :=
          core.result.Result.Ok.inj (Result.ok_injective (hL'.symm.trans hLoad0))
        subst hInEq
        have hEq := hP'.symm.trans hPrep
        have hOk := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hEq))
        cases hOk
        rfl)
  | some sz =>
    subst hc
    obtain ⟨masterAcc, is_native, ma, payer, sysAcc, planned, hm, _, hma, hpayer, hsystem, hplan, hmake⟩ :=
      prepare_terminal_creation_exact (logged solana) pool infos inputs0 rent ((), []) (r1, pre)
        layout ready plan feePlan (some sz) hPrep
    obtain ⟨ma', hma', hMaOwnerNe⟩ :=
      prepare_created_some_owner_ne_pool eqRow (logged solana) pool infos inputs0 rent ((), []) (r1, pre)
        layout ready plan feePlan sz hPrep
    have hMaEq : ma' = ma := Result.ok_injective (hma'.symm.trans hma)
    subst ma'
    obtain ⟨_, hn | ⟨seed, copy, hcall, hcreated, preparation, hcheck, hne⟩⟩ :=
      marker_creation_result (logged solana) ((), []) (r1, pre) pool masterAcc
        ma payer sysAcc (terminalMarkerSeeds inputs0) planned ready rent (some sz) hmake
    · cases hn.1
    · have hp : preparation = .PopulateProgramOwnedZeroed := by
        cases preparation <;>
          simp_all [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
            nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1.eq,
            nullifier.NullifierMarkerPreparationV1.read_discriminant]
      subst hp
      have hCopyOwner : copy.copied_owner = pool := (populated_copy eqRow pool ma copy hcheck).1
      obtain ⟨recorded, he, trace⟩ := seed_creation_log solana clone payer ma masterAcc sysAcc seed
        _ pool (terminalMarkerSeeds inputs0) rent ((), []) (r1, pre) copy hcall
      simp only [List.nil_append] at he
      have hTraceShape :
          ∃ (ixC : solana_instruction.Instruction) (initC : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
            (rInC rOutC : processor.SolanaPoolCpiRuntimeV1),
            recorded = initC ++ [.invoke_signed_copy_v1 rInC rOutC ixC
              (seedCreationInfos payer ma masterAcc sysAcc)
              (seedCreationSeeds (terminalMarkerSeeds inputs0)) 1#usize (.Ok copy)] ∧
            instructionWritable ixC ma.key ∧
            (∀ (signed' : SignedInvocationPostState) (b0 : PhysicalAccountState),
              (b0 ma.key).copied_owner ≠ pool →
              (∀ ix' infos' seeds' b key,
                signed' ix' infos' seeds' b key =
                  if ix' = ixC ∧ infos' = seedCreationInfos payer ma masterAcc sysAcc ∧
                     seeds' = seedCreationSeeds (terminalMarkerSeeds inputs0) ∧
                     key = ma.key ∧ (b key).copied_owner ≠ pool
                  then copy else b key) →
              signed' ixC (seedCreationInfos payer ma masterAcc sysAcc)
                (seedCreationSeeds (terminalMarkerSeeds inputs0))
                (fold idInvokePost signed' idInvokePost concreteWritePost b0 (initC.map Entry.pool)) ma.key = copy) := by
        match (), r1, recorded, trace with
        | _, _, _, .create r s _ _ i builder _ =>
          refine ⟨i, [], r, s, rfl, hMarkerWritableInCreate _ _ _ _ _ _ _ i builder, ?_⟩
          intro signed' b0 hNe hDef
          simp [fold, List.map, List.foldl, hDef, hNe]
        | _, _, _, .allocate r m s _ a i _ assignBuilder _ _ =>
          refine ⟨i, [.invoke_signed r m a (seedCreationInfos payer ma masterAcc sysAcc)
              (seedCreationSeeds (terminalMarkerSeeds inputs0)) (.Ok ())], m, s, rfl,
            hMarkerWritableInAssign _ _ _ _ i assignBuilder, ?_⟩
          intro signed' b0 hNe hDef
          simp only [fold, List.map, List.foldl, effect, poolEffect, hDef]
          by_cases hEqA : a = i
          · subst hEqA
            simp [hNe, hCopyOwner]
          · simp [hEqA, hNe]
        | _, _, _, .fundAllocate r f a s _ _ t al i _ _ assignBuilder _ _ _ =>
          refine ⟨i,
            [.invoke r f t (seedCreationInfos payer ma masterAcc sysAcc) (.Ok ()),
             .invoke_signed f a al (seedCreationInfos payer ma masterAcc sysAcc)
               (seedCreationSeeds (terminalMarkerSeeds inputs0)) (.Ok ())], a, s, rfl,
            hMarkerWritableInAssign _ _ _ _ i assignBuilder, ?_⟩
          intro signed' b0 hNe hDef
          simp only [fold, List.map, List.foldl, effect, poolEffect, idInvokePost, hDef]
          by_cases hEqAl : al = i
          · subst hEqAl
            simp [hNe, hCopyOwner]
          · simp [hEqAl, hNe]
      obtain ⟨ixC, initC, rInC, rOutC, hRecEq, hWritableC, hApplyC⟩ := hTraceShape
      let createExecute : SignedCopyOneSemantics := account_write.invoke_signed_copy_v1
      let unsigned : InvocationPostState := idInvokePost
      let signed : SignedInvocationPostState := fun ix' infos' seeds' b key =>
        if ix' = ixC ∧ infos' = seedCreationInfos payer ma masterAcc sysAcc ∧
           seeds' = seedCreationSeeds (terminalMarkerSeeds inputs0) ∧
           key = ma.key ∧ (b key).copied_owner ≠ pool
        then copy else b key
      let VerifierAccepts : VerifierAcceptance := fun _ _ _ => True
      let response : InvocationSemantics := fun ix' infos' _ => account_write.invoke_for_return_data_v1 ix' infos'
      let verifier : InvocationPostState := idInvokePost
      let execute : SignedCopyTwoSemantics := account_write.invoke_signed_copy_two_v1
      let writePost : WriteDataPostState := concreteWritePost
      let lamportPost : AspisRefine.NativeSol.TransferLamportsPostState := AspisContracts.concreteTransferLamportsPost
      let before : PhysicalAccountState := witnessEntry infos cellBytes cellLamports (emptyAccountCopy system)
      let after : PhysicalAccountState := fold32 unsigned signed verifier writePost lamportPost before out
      let e : Execution21 := .call ix infos [] before after true (.atom before after)
      let tx : Transaction21 :=
        { instructions := [e], before := before, entry := before, tentative := after,
          rolledBack := before, committed := true }
      let t : ObservedTransaction13 := (tx, [])
      let ts : List ObservedTransaction13 := [t]
      have hEO : EntryOwner8 infos e.pre := by
        intro i a ha
        have hAt := witnessEntry_at eqRow infos hUnique cellBytes cellLamports (emptyAccountCopy system) i a ha
        change a.owner = (witnessEntry infos cellBytes cellLamports (emptyAccountCopy system) a.key).copied_owner
        rw [hAt]
      have hED : AspisContracts.EntryData cellBytes infos e := by
        intro i a ha
        have hAt := witnessEntry_at eqRow infos hUnique cellBytes cellLamports (emptyAccountCopy system) i a ha
        change cellBytes a.data = (witnessEntry infos cellBytes cellLamports (emptyAccountCopy system) a.key).copied_data.deref
        rw [hAt]
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      have hEL : AspisContracts.EntryLamports cellLamports infos e := by
        intro i a ha
        have hAt := witnessEntry_at eqRow infos hUnique cellBytes cellLamports (emptyAccountCopy system) i a ha
        change cellLamports a.lamports = (witnessEntry infos cellBytes cellLamports (emptyAccountCopy system) a.key).copied_lamports
        rw [hAt]
      have hBeforeMaNe : (before ma.key).copied_owner ≠ pool := by
        have hEqOwn : ma.owner = (before ma.key).copied_owner := hEO layout.marker_index ma hma
        rw [← hEqOwn]
        exact hMaOwnerNe
      have hCreateVis : ∀ rent', solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent') →
          TerminalCreationCopyVisible createExecute unsigned signed verifier writePost
            e.pre pool infos ix.data.slice rent' () := by
        intro rent' hRent' inputs' layout' ready' plan' feePlan' n' r1' pre' initCalls' rIn' rOut'
          ix' infos' seeds' index' copy' account' hLoad' hPrep' hPreEq' _ hIdx'
        have hRentEq : rent' = rent :=
          core.result.Result.Ok.inj (Result.ok_injective (hRent'.symm.trans hRent))
        subst rent'
        have hInEq : inputs' = inputs0 :=
          core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad0))
        subst inputs'
        have hEq := hPrep'.symm.trans hPrep
        have hPreSame : pre' = pre := congrArg Prod.snd (congrArg Prod.snd (Result.ok_injective hEq))
        have hListEq : initCalls' ++ [.invoke_signed_copy_v1 rIn' rOut' ix' infos' seeds' index' (.Ok copy')] =
            initC ++ [.invoke_signed_copy_v1 rInC rOutC ixC
              (seedCreationInfos payer ma masterAcc sysAcc)
              (seedCreationSeeds (terminalMarkerSeeds inputs0)) 1#usize (.Ok copy)] := by
          rw [← hPreEq', hPreSame, he, hRecEq]
        have hRev := congrArg List.reverse hListEq
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons.injEq] at hRev
        have hInitEq : initCalls' = initC := List.reverse_injective hRev.2
        injection hRev.1 with _ _ hIxEq hInfosEq hSeedsEq hIdxValEq hResEq
        have hCopyEq : copy' = copy := core.result.Result.Ok.inj hResEq
        subst hInitEq hIxEq hInfosEq hSeedsEq hIdxValEq hCopyEq
        have hIdx1 : Slice.index_usize (seedCreationInfos payer ma masterAcc sysAcc) 1#usize = .ok ma := by
          simp [seedCreationInfos, Array.to_slice, Array.make, Slice.index_usize, Slice.from_val]
        have hAccEq : account' = ma := Result.ok_injective (hIdx'.symm.trans hIdx1)
        subst hAccEq
        exact hApplyC signed before hBeforeMaNe (fun _ _ _ _ _ => rfl)
      have hFaith : AspisContracts.RuntimeFaithfulPool33 frozenSyscalls7 pool infos ix.data.slice
          unsigned signed verifier writePost lamportPost e :=
        pool_satisfier33 frozenSyscalls7 pool infos ix.data.slice
          unsigned signed verifier writePost lamportPost before out ix [] hTr
      have hRootClass : RootClassDS4 pool master cellBytes cellLamports createExecute
          unsigned signed verifier writePost lamportPost e :=
        RootClassDS4.poolRoot (PoolRootEntrypoint7.mk ix infos [] before after true (.atom before after)
          frozenSyscalls7 rfl hProg hEO hED hEL hCreateVis (fun _ => hMaster) hProc hFaith)
      have hTxClass : TxClassDS4 pool master cellBytes cellLamports createExecute
          unsigned signed verifier writePost lamportPost t := by
        refine TxClassDS4.committed system rfl ⟨systemId, fun _ => ⟨rfl, Or.inl rfl⟩⟩
          (Thread21.cons e [] before after rfl (Thread21.nil after)) ?_ ?_
        · intro r hr
          obtain rfl := List.mem_singleton.mp hr
          exact rfl
        · intro r hr
          obtain rfl := List.mem_singleton.mp hr
          exact hRootClass
      have hRootN : rootNullifier pool e = some n := rootNullifier_of_call hProg hLoad0 hNull
      have hCommNull : PoolSeq4.committedNullifiers pool ts = [n] := by
        simp [PoolSeq4.committedNullifiers, committedNullifiersMulti, rootsNullifiers, ts, t, tx, hRootN]
      have hSignedFrame : ∀ ix' infos' seeds' b key, ¬ instructionWritable ix' key →
          signed ix' infos' seeds' b key = b key := by
        intro ix' infos' seeds' b key hNotW
        dsimp only [signed]
        split
        · rename_i hCond
          rcases hCond with ⟨rfl, _, _, rfl, _⟩
          exact False.elim (hNotW hWritableC)
        · rfl
      refine ⟨ts, before, after, createExecute, unsigned, signed, VerifierAccepts, response,
        verifier, execute, writePost, lamportPost,
        ⟨rfl, rfl⟩,
        fun _ _ _ _ => rfl,
        fun _ _ _ _ _ _ => rfl,
        fun ix' infos' seeds' b _ key hNotW => hSignedFrame ix' infos' seeds' b key hNotW,
        fun ix' infos' seeds' _ _ b _ key hNotW => hSignedFrame ix' infos' seeds' b key hNotW,
        concrete_verifierBoundary,
        fun _ _ _ _ _ _ _ _ => rfl,
        fun _ _ _ _ _ => rfl,
        fun ix' infos' seeds' _ _ _ _ b _ key hNotW => hSignedFrame ix' infos' seeds' b key hNotW,
        concreteWritePost_writeBoundary,
        concreteWritePost_writeFrame,
        AspisContracts.transferLamportsPoolFnV2_satisfier,
        fun ix' b key hOwn _ => ⟨fun _ => ⟨rfl, rfl, Nat.le_refl _⟩,
          fun infos' seeds' => by
            dsimp only [signed]
            simp [hOwn],
          fun _ => ⟨rfl, rfl, Nat.le_refl _⟩⟩,
        fun t' ht' => (List.mem_singleton.mp ht') ▸ hTxClass,
        ⟨n, hCommNull⟩,
        by rw [hCommNull]; exact List.cons_ne_nil _ _⟩

/-! ## 3. Native-SOL Terminal Withdrawal Non-Vacuity Witness (Task 4, `gm-dsinv6`) -/

/-- **NATIVE-SOL NON-VACUITY WITNESS (Task 4)**:
Given a successful real entrypoint run `processor.process_instruction pool infos ix.data.slice = .ok (.Ok ())`
whose terminal preparation selects a **Native-SOL withdrawal** (`plan = some (.Native wplan)`),
proves:
1. ALL hypotheses of `PoolSeq4.pool_sequence_no_double_spend` hold (using adopted
   `concreteTransferLamportsPost` / `transferLamportsPoolFnV2_satisfier`,
   `RuntimeFaithfulPool32`, `PoolRootEntrypoint6`, and `TxClassDS4`);
2. The extended `processTrace32` log explicitly contains the direct lamport write
   `Entry32.TRANSFER_LAMPORTS va da wplan.amount (.Ok ()) ∈ log` (so `RuntimeFaithfulPool32`
   and `RuntimeFaithful32` are TRUE — not vacuously or falsely omitting native settlement!);
3. `committedNullifiers pool ts = [n] ≠ []`. -/
theorem pool_sequence_no_double_spend_nonvacuous_native
    (pool master token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hCodecBridge : PoolVerifierCodecBridge)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    -- One successful native-SOL terminal withdrawal run through the real entrypoint:
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (inputs0 : pair_forest.TerminalInputsV1)
    (rent0 : solana_rent.Rent)
    (layout0 : pair_forest.PairForestSpendLayoutV1)
    (ready0 : nullifier.PlannedPairForestNullifierMarkerV1)
    (wplan : vault.NativeWithdrawalTransferPlanV1)
    (feePlan0 : Option pair_forest.TerminalWithdrawalPlanV1)
    (created0 : Option Usize) (r10 : processor.SolanaPoolCpiRuntimeV1)
    (hProg : ix.program_id = pool)
    (hRent0 : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent0))
    (hLoad0 : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs0))
    (hNativePrep : pair_forest.prepare_terminal_marker_v1 solana pool infos inputs0 rent0 () =
      .ok (.Ok (layout0, ready0, some (.Native wplan), feePlan0, created0), r10))
    (hMaster : ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master)
    (hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ()))
    (hMarkerWritableInCreate :
      ∀ (payer account base : solana_pubkey.Pubkey) (seed : Str) (amount size : U64)
        (owner : solana_pubkey.Pubkey) (ci : solana_instruction.Instruction),
        solana_system_interface.instruction.create_account_with_seed payer account base seed amount size owner = .ok ci →
        instructionWritable ci account)
    (hMarkerWritableInAssign :
      ∀ (account base : solana_pubkey.Pubkey) (seed : Str)
        (owner : solana_pubkey.Pubkey) (ai : solana_instruction.Instruction),
        solana_system_interface.instruction.assign_with_seed account base seed owner = .ok ai →
        instructionWritable ai account) :
    ∃ (ts : List ObservedTransaction13)
      (before after : PhysicalAccountState)
      (createExecute : SignedCopyOneSemantics)
      (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
      (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
      (verifier : InvocationPostState)
      (execute : SignedCopyTwoSemantics)
      (writePost : WriteDataPostState)
      (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
      (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
      (va da : solana_account_info.AccountInfo),
      Transactions13 ts before after ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute ∧
      AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned ∧
      AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed ∧
      AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
        (verifierInvocation VerifierAccepts response) ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame
        (verifierInvocation VerifierAccepts response) verifier ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute ∧
      AspisContracts.RuntimeCpi.poolFrame execute signed ∧
      AspisContracts.AccountWriteBoundary.poolWriteData writePost ∧
      AspisContracts.AccountWriteBoundary.poolFrame12 writePost ∧
      AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost ∧
      PoolCpiOwnerWriteRow pool unsigned signed verifier ∧
      (∀ t ∈ ts, TxClassDS4 pool master cellBytes cellLamports createExecute
        unsigned signed verifier writePost lamportPost t) ∧
      processTrace32 pool infos ix.data.slice [] = .ok (.Ok (), log) ∧
      Slice.index_usize infos layout0.token_start = .ok va ∧
      Slice.index_usize infos (Std.Usize.wrapping_add layout0.token_start 1#usize) = .ok da ∧
      account_write.transfer_lamports_v1 va da wplan.amount = .ok (.Ok ()) ∧
      Entry32.TRANSFER_LAMPORTS va da wplan.amount (.Ok ()) ∈ log ∧
      (∃ n, PoolSeq4.committedNullifiers pool ts = [n]) ∧
      PoolSeq4.committedNullifiers pool ts ≠ [] := by
  obtain ⟨out, clock, rent, layout, ready, plan, feePlan, created, r1, pre, n,
    hRent, hTr, hRun32, _, _, _⟩ :=
    process_instruction_terminal_unique_and_stages cellBytes hBorrowCarried hProg hLoad0 hProc
  have hRentEq : rent = rent0 :=
    core.result.Result.Ok.inj (Result.ok_injective (hRent.symm.trans hRent0))
  subst rent
  obtain ⟨va, da, hva, hda, hTransfer, hMemLamport⟩ :=
    native_terminal_withdrawal_run32_has_lamport_entry solana pool infos ix.data.slice
      clock.slot rent0 () () out hRun32 inputs0 layout0 ready0 wplan feePlan0 created0 r10
      hLoad0 hNativePrep
  obtain ⟨ts, before, after, createExecute, unsigned, signed, VerifierAccepts, response,
    verifier, execute, writePost, lamportPost, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16⟩ :=
    pool_sequence_no_double_spend_nonvacuous_any pool master token system systemId tokenId
      hPoolNeSys hPoolNeTok hCodecBridge eqRow bytesRow clone metas builders createMeta
      allocateMeta assignMeta transferMeta cellBytes hBorrowCarried cellLamports hLamportsCarried
      ix infos inputs0 hProg hLoad0 hMaster hProc hMarkerWritableInCreate hMarkerWritableInAssign
  exact ⟨ts, before, after, createExecute, unsigned, signed, VerifierAccepts, response,
    verifier, execute, writePost, lamportPost, out, va, da,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    hTr, hva, hda, hTransfer, hMemLamport, h15, h16⟩

/-! ## 4. Non-Vacuity of `same_tx_double_spend_aborts` -/

/-- **NON-VACUITY OF `same_tx_double_spend_aborts`**:
Given ANY successful terminal request load `load_terminal_inputs_v1` yielding nullifier `n`,
there exist concrete runtime interpretations and a transaction `t` satisfying **EVERY**
hypothesis of `same_tx_double_spend_aborts`, including `TxClassDS4` and
`¬ (txNullifiers pool t).Nodup` (`txNullifiers pool t = [n, n]`). -/
theorem same_tx_double_spend_aborts_nonvacuous
    (pool master token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1)
    (n : NullifierWords)
    (hProg : ix.program_id = pool)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs))
    (hNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok n) :
    ∃ (t : ObservedTransaction13)
      (createExecute : SignedCopyOneSemantics)
      (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
      (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
      (verifier : InvocationPostState)
      (execute : SignedCopyTwoSemantics)
      (writePost : WriteDataPostState)
      (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState),
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute ∧
      AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned ∧
      AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed ∧
      AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
        (verifierInvocation VerifierAccepts response) ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame
        (verifierInvocation VerifierAccepts response) verifier ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute ∧
      AspisContracts.RuntimeCpi.poolFrame execute signed ∧
      AspisContracts.AccountWriteBoundary.poolWriteData writePost ∧
      AspisContracts.AccountWriteBoundary.poolFrame12 writePost ∧
      AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost ∧
      PoolCpiOwnerWriteRow pool unsigned signed verifier ∧
      TxClassDS4 pool master cellBytes cellLamports createExecute
        unsigned signed verifier writePost lamportPost t ∧
      txNullifiers pool t = [n, n] ∧
      ¬ (txNullifiers pool t).Nodup := by
  let s0 : PhysicalAccountState := fun _ => emptyAccountCopy system
  let e : Execution21 := .call ix infos [] s0 s0 false (.atom s0 s0)
  let tx : Transaction21 :=
    { instructions := [e, e], before := s0, entry := s0, tentative := s0,
      rolledBack := s0, committed := false }
  let t : ObservedTransaction13 := (tx, [])
  have hFailedRow : FailedTransactionRow43 system tx := by
    refine ⟨system, none, rfl, (fun _ h => by cases h), fun _ => rfl, Nat.le_refl _,
      fun _ _ => rfl, fun _ _ => rfl⟩
  have hTxClass : TxClassDS4 pool master cellBytes cellLamports account_write.invoke_signed_copy_v1
      idInvokePost idSignedPost idInvokePost concreteWritePost
      AspisContracts.concreteTransferLamportsPost t :=
    TxClassDS4.failed system systemId rfl hFailedRow
  have hRootN : rootNullifier pool e = some n := rootNullifier_of_call hProg hLoad hNull
  have hTxNull : txNullifiers pool t = [n, n] := by
    simp [txNullifiers, rootsNullifiers, t, tx, hRootN]
  have hNotNodup : ¬ (txNullifiers pool t).Nodup := by
    rw [hTxNull]
    simp
  refine ⟨t, account_write.invoke_signed_copy_v1, idInvokePost, idSignedPost,
    fun _ _ _ => True, fun ix' infos' _ => account_write.invoke_for_return_data_v1 ix' infos',
    idInvokePost, account_write.invoke_signed_copy_two_v1, concreteWritePost,
    AspisContracts.concreteTransferLamportsPost,
    fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ => rfl,
    concrete_verifierBoundary,
    fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ => rfl,
    concreteWritePost_writeBoundary,
    concreteWritePost_writeFrame,
    AspisContracts.transferLamportsPoolFnV2_satisfier,
    fun _ _ _ _ _ => ⟨fun _ => ⟨rfl, rfl, Nat.le_refl _⟩,
      fun _ _ => ⟨rfl, rfl, Nat.le_refl _⟩, fun _ => ⟨rfl, rfl, Nat.le_refl _⟩⟩,
    hTxClass, hTxNull, hNotNodup⟩

/-! ## 5. Direct Contrast: Changing-State Consistency vs. Refutation of `hRootBorrow` -/

/-- Direct witness that adopted `PoolBorrowCarried` + per-root `EntryData`
supports TWO threaded roots reading the SAME account key `k` whose data changes
between root 1 and root 2, whereas Pass 4's `hRootBorrow` derives `False` from
ANY single successful `try_borrow_data` + `deref`. -/
theorem carried_borrow_changing_state_consistent
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (ix : solana_instruction.Instruction)
    (a1 a2 : solana_account_info.AccountInfo)
    (hSameKey : a1.key = a2.key)
    (g1 rel1 g2 rel2) (s1 s2 : Slice U8)
    (hBorr1 : solana_account_info.AccountInfo.try_borrow_data a1 = .ok (.Ok g1, rel1))
    (hDeref1 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g1 = .ok s1)
    (hBorr2 : solana_account_info.AccountInfo.try_borrow_data a2 = .ok (.Ok g2, rel2))
    (hDeref2 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g2 = .ok s2)
    (hDiff : s1 ≠ s2)
    (owner : solana_pubkey.Pubkey) :
    (∃ (st1 st2 st3 : PhysicalAccountState) (r1 r2 : Execution21),
      let infos1 := Array.to_slice (Array.make 1#usize [a1])
      let infos2 := Array.to_slice (Array.make 1#usize [a2])
      r1 = .call ix infos1 [] st1 st2 true (.atom st1 st2) ∧
      r2 = .call ix infos2 [] st2 st3 true (.atom st2 st3) ∧
      r1.post = r2.pre ∧
      AspisContracts.EntryData cellBytes infos1 r1 ∧
      AspisContracts.EntryData cellBytes infos2 r2 ∧
      (r1.pre a1.key).copied_data.deref ≠ (r2.pre a1.key).copied_data.deref) ∧
    ¬ (∀ root : Execution21,
        AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
          (fun key => (root.pre key).copied_data.deref)) := by
  have hCell1 : cellBytes a1.data = s1 := (carried a1 g1 rel1 s1 hBorr1 hDeref1).symm
  have hCell2 : cellBytes a2.data = s2 := (carried a2 g2 rel2 s2 hBorr2 hDeref2).symm
  let c1 : account_write.AccountCopyV1 := { copied_owner := owner, copied_lamports := 0#u64, copied_data := ⟨s1⟩ }
  let c2 : account_write.AccountCopyV1 := { copied_owner := owner, copied_lamports := 0#u64, copied_data := ⟨s2⟩ }
  let st1 : PhysicalAccountState := fun _ => c1
  let st2 : PhysicalAccountState := fun _ => c2
  let infos1 := Array.to_slice (Array.make 1#usize [a1])
  let infos2 := Array.to_slice (Array.make 1#usize [a2])
  let r1 : Execution21 := .call ix infos1 [] st1 st2 true (.atom st1 st2)
  let r2 : Execution21 := .call ix infos2 [] st2 st2 true (.atom st2 st2)
  have hSingleton : ∀ (x y : solana_account_info.AccountInfo) (i : Usize),
      Slice.index_usize (Array.to_slice (Array.make 1#usize [x])) i = .ok y → y = x := by
    intro x y i hi
    cases hIv : i.val with
    | zero =>
      have hZero : i = 0#usize := UScalar.eq_of_val_eq (by simpa [Usize.ofNatCore_val_eq] using hIv)
      subst hZero
      simp [Slice.index_usize, Array.to_slice, Array.make] at hi
      exact hi.symm
    | succ k =>
      simp [Slice.index_usize, Array.to_slice, Array.make, hIv] at hi
  refine ⟨⟨st1, st2, st2, r1, r2, rfl, rfl, rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro i a ha
    have hEq := hSingleton a1 a i ha
    subst hEq
    simpa [r1, Execution21.pre, st1, c1, alloc.vec.Vec.deref, alloc.vec.Vec.val] using hCell1
  · intro i a ha
    have hEq := hSingleton a2 a i ha
    subst hEq
    simpa [r2, Execution21.pre, st2, c2, alloc.vec.Vec.deref, alloc.vec.Vec.val] using hCell2
  · simpa [r1, r2, Execution21.pre, st1, st2, c1, c2, alloc.vec.Vec.deref, alloc.vec.Vec.val] using hDiff
  · intro hAll
    have h1 := hAll (.atom st1 st1) a1 g1 rel1 s1 hBorr1 hDeref1
    have h2 := hAll (.atom st2 st2) a1 g1 rel1 s1 hBorr1 hDeref1
    have hEq : (st1 a1.key).copied_data.deref = (st2 a1.key).copied_data.deref := h1.symm.trans h2
    exact hDiff (by simpa [st1, st2, c1, c2, alloc.vec.Vec.deref, alloc.vec.Vec.val] using hEq)

/-! ## 6. Direct Typechecked Instantiations of Both Headline Theorems (SPL & Native SOL) -/

/-- Direct typechecked instantiation of `PoolSeq4.pool_sequence_no_double_spend`
on the concrete witness of `pool_sequence_no_double_spend_nonvacuous_any`. -/
theorem pool_sequence_no_double_spend_instantiated
    (pool master token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hCodecBridge : PoolVerifierCodecBridge)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (inputs0 : pair_forest.TerminalInputsV1)
    (hProg : ix.program_id = pool)
    (hLoad0 : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs0))
    (hMaster : ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master)
    (hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ()))
    (hMarkerWritableInCreate :
      ∀ (payer account base : solana_pubkey.Pubkey) (seed : Str) (amount size : U64)
        (owner : solana_pubkey.Pubkey) (ci : solana_instruction.Instruction),
        solana_system_interface.instruction.create_account_with_seed payer account base seed amount size owner = .ok ci →
        instructionWritable ci account)
    (hMarkerWritableInAssign :
      ∀ (account base : solana_pubkey.Pubkey) (seed : Str)
        (owner : solana_pubkey.Pubkey) (ai : solana_instruction.Instruction),
        solana_system_interface.instruction.assign_with_seed account base seed owner = .ok ai →
        instructionWritable ai account) :
    ∃ (ts : List ObservedTransaction13) (after : PhysicalAccountState) (n : NullifierWords),
      PoolSeq4.committedNullifiers pool ts = [n] ∧
      (PoolSeq4.committedNullifiers pool ts).Nodup ∧
      AspisSequenceInvariants.Multi.SpentOccupied (Occupied pool) (markerKey pool master)
        (PoolSeq4.committedNullifiers pool ts) after := by
  obtain ⟨ts, before, after, createExecute, unsigned, signed, VerifierAccepts, response,
    verifier, execute, writePost, lamportPost, hThread, hCreateB, hUFrame, hSFrame, hCFrame,
    hVerB, hVerFrame, hB, hFrame, hWB, hWF, hLB, hOwner, hClasses, ⟨n, hNull⟩, _⟩ :=
    pool_sequence_no_double_spend_nonvacuous_any pool master token system systemId tokenId
      hPoolNeSys hPoolNeTok hCodecBridge eqRow bytesRow clone metas builders createMeta
      allocateMeta assignMeta transferMeta cellBytes hBorrowCarried cellLamports hLamportsCarried
      ix infos inputs0 hProg hLoad0 hMaster hProc hMarkerWritableInCreate hMarkerWritableInAssign
  have hRes := pool_sequence_no_double_spend_single_master pool master token system ts before after hThread
    systemId tokenId hPoolNeSys hPoolNeTok hCodecBridge eqRow bytesRow clone metas builders
    createExecute hCreateB unsigned signed createMeta allocateMeta assignMeta transferMeta
    hUFrame hSFrame hCFrame VerifierAccepts response verifier hVerB hVerFrame execute hB hFrame
    writePost hWB hWF lamportPost hLB hOwner cellBytes hBorrowCarried cellLamports hLamportsCarried
    hClasses
  exact ⟨ts, after, n, hNull, hRes.1, hRes.2.1⟩

/-- Direct typechecked instantiation of `PoolSeq4.pool_sequence_no_double_spend`
on a concrete **Native-SOL terminal withdrawal** witness (Task 4), confirming both
headline double-spend security AND `Entry32.TRANSFER_LAMPORTS ∈ log`. -/
theorem pool_sequence_no_double_spend_instantiated_native
    (pool master token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hCodecBridge : PoolVerifierCodecBridge)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (inputs0 : pair_forest.TerminalInputsV1)
    (rent0 : solana_rent.Rent)
    (layout0 : pair_forest.PairForestSpendLayoutV1)
    (ready0 : nullifier.PlannedPairForestNullifierMarkerV1)
    (wplan : vault.NativeWithdrawalTransferPlanV1)
    (feePlan0 : Option pair_forest.TerminalWithdrawalPlanV1)
    (created0 : Option Usize) (r10 : processor.SolanaPoolCpiRuntimeV1)
    (hProg : ix.program_id = pool)
    (hRent0 : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent0))
    (hLoad0 : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs0))
    (hNativePrep : pair_forest.prepare_terminal_marker_v1 solana pool infos inputs0 rent0 () =
      .ok (.Ok (layout0, ready0, some (.Native wplan), feePlan0, created0), r10))
    (hMaster : ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master)
    (hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ()))
    (hMarkerWritableInCreate :
      ∀ (payer account base : solana_pubkey.Pubkey) (seed : Str) (amount size : U64)
        (owner : solana_pubkey.Pubkey) (ci : solana_instruction.Instruction),
        solana_system_interface.instruction.create_account_with_seed payer account base seed amount size owner = .ok ci →
        instructionWritable ci account)
    (hMarkerWritableInAssign :
      ∀ (account base : solana_pubkey.Pubkey) (seed : Str)
        (owner : solana_pubkey.Pubkey) (ai : solana_instruction.Instruction),
        solana_system_interface.instruction.assign_with_seed account base seed owner = .ok ai →
        instructionWritable ai account) :
    ∃ (ts : List ObservedTransaction13) (after : PhysicalAccountState) (n : NullifierWords)
      (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
      (va da : solana_account_info.AccountInfo),
      processTrace32 pool infos ix.data.slice [] = .ok (.Ok (), log) ∧
      Entry32.TRANSFER_LAMPORTS va da wplan.amount (.Ok ()) ∈ log ∧
      PoolSeq4.committedNullifiers pool ts = [n] ∧
      (PoolSeq4.committedNullifiers pool ts).Nodup ∧
      AspisSequenceInvariants.Multi.SpentOccupied (Occupied pool) (markerKey pool master)
        (PoolSeq4.committedNullifiers pool ts) after := by
  obtain ⟨ts, before, after, createExecute, unsigned, signed, VerifierAccepts, response,
    verifier, execute, writePost, lamportPost, log, va, da,
    hThread, hCreateB, hUFrame, hSFrame, hCFrame, hVerB, hVerFrame, hB, hFrame,
    hWB, hWF, hLB, hOwner, hClasses, hTr, _, _, _, hMem, ⟨n, hNull⟩, _⟩ :=
    pool_sequence_no_double_spend_nonvacuous_native pool master token system systemId tokenId
      hPoolNeSys hPoolNeTok hCodecBridge eqRow bytesRow clone metas builders createMeta
      allocateMeta assignMeta transferMeta cellBytes hBorrowCarried cellLamports hLamportsCarried
      ix infos inputs0 rent0 layout0 ready0 wplan feePlan0 created0 r10
      hProg hRent0 hLoad0 hNativePrep hMaster hProc hMarkerWritableInCreate hMarkerWritableInAssign
  have hRes := pool_sequence_no_double_spend_single_master pool master token system ts before after hThread
    systemId tokenId hPoolNeSys hPoolNeTok hCodecBridge eqRow bytesRow clone metas builders
    createExecute hCreateB unsigned signed createMeta allocateMeta assignMeta transferMeta
    hUFrame hSFrame hCFrame VerifierAccepts response verifier hVerB hVerFrame execute hB hFrame
    writePost hWB hWF lamportPost hLB hOwner cellBytes hBorrowCarried cellLamports hLamportsCarried
    hClasses
  exact ⟨ts, after, n, log, va, da, hTr, hMem, hNull, hRes.1, hRes.2.1⟩

/-- Direct typechecked instantiation of `PoolSeq4.same_tx_double_spend_aborts`
on the concrete witness of `same_tx_double_spend_aborts_nonvacuous`. -/
theorem same_tx_double_spend_aborts_instantiated
    (pool master token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1)
    (n : NullifierWords)
    (hProg : ix.program_id = pool)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs))
    (hNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok n) :
    ∃ t : ObservedTransaction13,
      txNullifiers pool t = [n, n] ∧
      t.1.committed = false ∧
      (∀ k, OccupiedMarker pool t.1.before k → OccupiedMarker pool t.1.after k) := by
  obtain ⟨t, createExecute, unsigned, signed, VerifierAccepts, response, verifier, execute,
    writePost, lamportPost, hCreateB, hUFrame, hSFrame, hCFrame, hVerB, hVerFrame, hB, hFrame,
    hWB, hWF, hLB, hOwner, hClass, hTxNull, hDup⟩ :=
    same_tx_double_spend_aborts_nonvacuous pool master token system systemId tokenId
      hPoolNeSys hPoolNeTok eqRow bytesRow clone metas builders createMeta allocateMeta
      assignMeta transferMeta cellBytes hBorrowCarried cellLamports hLamportsCarried
      ix infos inputs n hProg hLoad hNull
  have hRes := same_tx_double_spend_aborts_single_master pool master token system t
    systemId tokenId hPoolNeSys hPoolNeTok eqRow bytesRow clone metas builders
    createExecute hCreateB unsigned signed createMeta allocateMeta assignMeta transferMeta
    hUFrame hSFrame hCFrame VerifierAccepts response verifier hVerB hVerFrame execute hB hFrame
    writePost hWB hWF lamportPost hLB hOwner cellBytes hBorrowCarried cellLamports hLamportsCarried
    hClass hDup
  exact ⟨t, hTxNull, hRes.1, hRes.2⟩

/-! ## 7. Seventh Pass (`gm-dsinv7`): F4 Nested-Pool CPI Non-Vacuity & Multi-Slot Consistency -/

private theorem transactions13_append
    {ts1 ts2 : List ObservedTransaction13} {s0 s1 s2 : PhysicalAccountState}
    (h1 : Transactions13 ts1 s0 s1) (h2 : Transactions13 ts2 s1 s2) :
    Transactions13 (ts1 ++ ts2) s0 s2 := by
  induction ts1 generalizing s0 with
  | nil =>
    cases h1
    exact h2
  | cons t rest ih =>
    exact ⟨h1.1, ih h1.2⟩

/-- **MANDATORY F4 NON-VACUITY WITNESS (Task 3, `gm-dsinv7`)**:
Exhibits a concrete 2-transaction sequence `ts = ts1 ++ [t2]` satisfying
**EVERY** hypothesis of `PoolSeq4.pool_sequence_no_double_spend`, containing
BOTH:
1. A committed top-level Pool terminal root (with `committedNullifiers pool ts = [n] ≠ []`
   and `processor.runtime_stack_height_v1 = .ok top`), AND
2. A committed non-Pool root (`ixAttacker.program_id = attacker ≠ pool`) whose
   body ACTUALLY attempts a nested Pool CPI
   `eNested = .call ixNested infosNested [] after after false (.atom after after)`
   (`ixNested.program_id = pool`, `success = false`), exercising `NestedPoolGate7`
   non-vacuously with per-invocation `envNested.stackHeight = .ok nestedHeight`,
   `nestedHeight ≠ top`, and `processAt7 envNested pool infosNested ixNested.data.slice ≠ .ok (.Ok ())`. -/
theorem pool_sequence_no_double_spend_nonvacuous_f4_nested
    (pool master token system attacker : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hAttackerNePool : attacker ≠ pool)
    (top : Usize)
    (hTop : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (hCodecBridge : PoolVerifierCodecBridge)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    -- Top-level Pool terminal call:
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (inputs0 : pair_forest.TerminalInputsV1)
    (hProg : ix.program_id = pool)
    (hLoad0 : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs0))
    (hMaster : ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master)
    (hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ()))
    (hMarkerWritableInCreate :
      ∀ (payer account base : solana_pubkey.Pubkey) (seed : Str) (amount size : U64)
        (owner : solana_pubkey.Pubkey) (ci : solana_instruction.Instruction),
        solana_system_interface.instruction.create_account_with_seed payer account base seed amount size owner = .ok ci →
        instructionWritable ci account)
    (hMarkerWritableInAssign :
      ∀ (account base : solana_pubkey.Pubkey) (seed : Str)
        (owner : solana_pubkey.Pubkey) (ai : solana_instruction.Instruction),
        solana_system_interface.instruction.assign_with_seed account base seed owner = .ok ai →
        instructionWritable ai account)
    -- Non-Pool attacker root attempting a nested Pool CPI:
    (ixAttacker ixNested : solana_instruction.Instruction)
    (infosAttacker infosNested : Slice solana_account_info.AccountInfo)
    (hAttackerProg : ixAttacker.program_id = attacker)
    (hNestedProg : ixNested.program_id = pool) :
    ∃ (ts : List ObservedTransaction13)
      (before after : PhysicalAccountState)
      (createExecute : SignedCopyOneSemantics)
      (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
      (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
      (verifier : InvocationPostState)
      (execute : SignedCopyTwoSemantics)
      (writePost : WriteDataPostState)
      (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
      (t2 : ObservedTransaction13)
      (eAttacker eNested : Execution21)
      (envNested : InvocationSyscalls7)
      (nestedHeight : Usize),
      Transactions13 ts before after ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute ∧
      AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned ∧
      AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed ∧
      AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
        (verifierInvocation VerifierAccepts response) ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame
        (verifierInvocation VerifierAccepts response) verifier ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute ∧
      AspisContracts.RuntimeCpi.poolFrame execute signed ∧
      AspisContracts.AccountWriteBoundary.poolWriteData writePost ∧
      AspisContracts.AccountWriteBoundary.poolFrame12 writePost ∧
      AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost ∧
      PoolCpiOwnerWriteRow pool unsigned signed verifier ∧
      (∀ t ∈ ts, TxClassDS4 pool master cellBytes cellLamports createExecute
        unsigned signed verifier writePost lamportPost t) ∧
      -- Non-empty top-level Pool terminal nullifier list:
      (∃ n, PoolSeq4.committedNullifiers pool ts = [n]) ∧
      PoolSeq4.committedNullifiers pool ts ≠ [] ∧
      -- Top-level Pool observed `stackHeight = top` while nested Pool CPI observed `nestedHeight ≠ top`:
      processor.runtime_stack_height_v1 = .ok top ∧
      envNested.stackHeight = .ok nestedHeight ∧
      nestedHeight ≠ top ∧
      processAt7 envNested pool infosNested ixNested.data.slice ≠ .ok (.Ok ()) ∧
      -- Non-Pool root attempting a failed nested Pool CPI is actually in `ts`:
      t2 ∈ ts ∧
      t2.1.committed = true ∧
      eAttacker ∈ t2.1.instructions ∧
      eAttacker = .call ixAttacker infosAttacker [] after after true eNested ∧
      eNested = .call ixNested infosNested [] after after false (.atom after after) := by
  have hTopStack : processor.runtime_stack_height_v1 = .ok top :=
    processAt7_stackHeight_eq_top frozenSyscalls7 pool infos ix.data.slice top hTop hProc
  obtain ⟨ts1, before, after, createExecute, unsigned, signed, VerifierAccepts, response,
    verifier, execute, writePost, lamportPost, hThread1, hCreateB, hUFrame, hSFrame, hCFrame,
    hVerB, hVerFrame, hB, hFrame, hWB, hWF, hLB, hOwner, hClasses1, ⟨n, hNull1⟩, _⟩ :=
    pool_sequence_no_double_spend_nonvacuous_any pool master token system systemId tokenId
      hPoolNeSys hPoolNeTok hCodecBridge eqRow bytesRow clone metas builders createMeta
      allocateMeta assignMeta transferMeta cellBytes hBorrowCarried cellLamports hLamportsCarried
      ix infos inputs0 hProg hLoad0 hMaster hProc hMarkerWritableInCreate hMarkerWritableInAssign
  let nestedHeight : Usize := if top = 2#usize then 3#usize else 2#usize
  have hNeTop : nestedHeight ≠ top := by
    dsimp only [nestedHeight]
    split
    · rename_i hEq
      subst hEq
      decide
    · rename_i hNe
      exact Ne.symm hNe
  let envNested : InvocationSyscalls7 :=
    { stackHeight := .ok nestedHeight
      clock := frozenSyscalls7.clock
      rent := frozenSyscalls7.rent }
  let eNested : Execution21 := .call ixNested infosNested [] after after false (.atom after after)
  let eAttacker : Execution21 := .call ixAttacker infosAttacker [] after after true eNested
  let tx2 : Transaction21 :=
    { instructions := [eAttacker], before := after, entry := after, tentative := after,
      rolledBack := after, committed := true }
  let t2 : ObservedTransaction13 := (tx2, [])
  let ts : List ObservedTransaction13 := ts1 ++ [t2]
  have hThread : Transactions13 ts before after :=
    transactions13_append hThread1 ⟨rfl, rfl⟩
  have hAttackerNe : ixAttacker.program_id ≠ pool := by
    rw [hAttackerProg]; exact hAttackerNePool
  have hEpAttacker : TreeEndpoints eAttacker := by
    exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  have hAtomAttacker : AtomPoolOwnerWrite pool ixAttacker.program_id eNested := by
    intro _ k hOwn
    exact ⟨rfl, hOwn, Nat.le_refl _⟩
  have hGateAttacker : NestedPoolGate7 pool eNested := by
    refine ⟨fun _ => ⟨envNested, nestedHeight, top, rfl, hTop, hNeTop,
      nested_outcome_satisfier7 envNested pool nestedHeight top ixNested infosNested [] after after
        (.atom after after)⟩, trivial⟩
  have hRootAttacker : RootClassDS4 pool master cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost eAttacker :=
    RootClassDS4.nonPoolRoot ixAttacker infosAttacker [] after after true eNested
      rfl hAttackerNe hEpAttacker hAtomAttacker hGateAttacker
  have hTx2Class : TxClassDS4 pool master cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t2 := by
    refine TxClassDS4.committed system rfl ⟨systemId, fun _ => ⟨rfl, Or.inl rfl⟩⟩
      (Thread21.cons eAttacker [] after after rfl (Thread21.nil after)) ?_ ?_
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact rfl
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact hRootAttacker
  have hClasses : ∀ t ∈ ts, TxClassDS4 pool master cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t := by
    intro t ht
    rcases List.mem_append.mp ht with hIn1 | hIn2
    · exact hClasses1 t hIn1
    · obtain rfl := List.mem_singleton.mp hIn2
      exact hTx2Class
  have hAttackerNullNone : rootNullifier pool eAttacker = none :=
    nonPool_rootNullifier_none hAttackerNe
  have hCommNull : PoolSeq4.committedNullifiers pool ts = [n] := by
    unfold PoolSeq4.committedNullifiers committedNullifiersMulti at hNull1 ⊢
    rw [List.flatMap_append, hNull1]
    simp [List.flatMap, rootsNullifiers, t2, tx2, hAttackerNullNone]
  have hNestedRejected : processAt7 envNested pool infosNested ixNested.data.slice ≠ .ok (.Ok ()) :=
    nested_not_success7 envNested pool infosNested ixNested.data.slice nestedHeight top rfl hTop hNeTop
  refine ⟨ts, before, after, createExecute, unsigned, signed, VerifierAccepts, response,
    verifier, execute, writePost, lamportPost, t2, eAttacker, eNested, envNested, nestedHeight,
    hThread, hCreateB, hUFrame, hSFrame, hCFrame, hVerB, hVerFrame, hB, hFrame, hWB, hWF, hLB,
    hOwner, hClasses, ⟨n, hCommNull⟩, by rw [hCommNull]; exact List.cons_ne_nil _ _,
    hTopStack, rfl, hNeTop, hNestedRejected,
    List.mem_append_right ts1 (List.mem_singleton_self t2), rfl, List.mem_singleton_self eAttacker,
    rfl, rfl⟩

/-- Direct typechecked instantiation of `PoolSeq4.pool_sequence_no_double_spend`
on the F4 witness sequence (containing BOTH a committed top-level Pool terminal
root AND a non-Pool root attempting a failed nested Pool CPI). -/
theorem pool_sequence_no_double_spend_instantiated_f4_nested
    (pool master token system attacker : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hAttackerNePool : attacker ≠ pool)
    (top : Usize)
    (hTop : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (hCodecBridge : PoolVerifierCodecBridge)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (inputs0 : pair_forest.TerminalInputsV1)
    (hProg : ix.program_id = pool)
    (hLoad0 : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs0))
    (hMaster : ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master)
    (hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ()))
    (hMarkerWritableInCreate :
      ∀ (payer account base : solana_pubkey.Pubkey) (seed : Str) (amount size : U64)
        (owner : solana_pubkey.Pubkey) (ci : solana_instruction.Instruction),
        solana_system_interface.instruction.create_account_with_seed payer account base seed amount size owner = .ok ci →
        instructionWritable ci account)
    (hMarkerWritableInAssign :
      ∀ (account base : solana_pubkey.Pubkey) (seed : Str)
        (owner : solana_pubkey.Pubkey) (ai : solana_instruction.Instruction),
        solana_system_interface.instruction.assign_with_seed account base seed owner = .ok ai →
        instructionWritable ai account)
    (ixAttacker ixNested : solana_instruction.Instruction)
    (infosAttacker infosNested : Slice solana_account_info.AccountInfo)
    (hAttackerProg : ixAttacker.program_id = attacker)
    (hNestedProg : ixNested.program_id = pool) :
    ∃ (ts : List ObservedTransaction13) (after : PhysicalAccountState) (n : NullifierWords)
      (t2 : ObservedTransaction13) (eAttacker eNested : Execution21),
      t2 ∈ ts ∧
      eAttacker ∈ t2.1.instructions ∧
      eAttacker = .call ixAttacker infosAttacker [] after after true eNested ∧
      eNested = .call ixNested infosNested [] after after false (.atom after after) ∧
      PoolSeq4.committedNullifiers pool ts = [n] ∧
      (PoolSeq4.committedNullifiers pool ts).Nodup ∧
      AspisSequenceInvariants.Multi.SpentOccupied (Occupied pool) (markerKey pool master)
        (PoolSeq4.committedNullifiers pool ts) after := by
  obtain ⟨ts, before, after, createExecute, unsigned, signed, VerifierAccepts, response,
    verifier, execute, writePost, lamportPost, t2, eAttacker, eNested, _, _,
    hThread, hCreateB, hUFrame, hSFrame, hCFrame, hVerB, hVerFrame, hB, hFrame,
    hWB, hWF, hLB, hOwner, hClasses, ⟨n, hNull⟩, _, _, _, _, _, ht2, _, heAtt, hEqAtt, hEqNest⟩ :=
    pool_sequence_no_double_spend_nonvacuous_f4_nested pool master token system attacker
      systemId tokenId hPoolNeSys hPoolNeTok hAttackerNePool top hTop hCodecBridge eqRow bytesRow
      clone metas builders createMeta allocateMeta assignMeta transferMeta cellBytes hBorrowCarried
      cellLamports hLamportsCarried ix infos inputs0 hProg hLoad0 hMaster hProc
      hMarkerWritableInCreate hMarkerWritableInAssign ixAttacker ixNested infosAttacker infosNested
      hAttackerProg hNestedProg
  have hRes := pool_sequence_no_double_spend_single_master pool master token system ts before after hThread
    systemId tokenId hPoolNeSys hPoolNeTok hCodecBridge eqRow bytesRow clone metas builders
    createExecute hCreateB unsigned signed createMeta allocateMeta assignMeta transferMeta
    hUFrame hSFrame hCFrame VerifierAccepts response verifier hVerB hVerFrame execute hB hFrame
    writePost hWB hWF lamportPost hLB hOwner cellBytes hBorrowCarried cellLamports hLamportsCarried
    hClasses
  exact ⟨ts, after, n, t2, eAttacker, eNested, ht2, heAtt, hEqAtt, hEqNest, hNull, hRes.1, hRes.2.1⟩

/-- Direct refutation of Pass 6's constant-syscall model on attacker shape F4:
if top-level `processor.process_instruction` succeeds AND a nested Pool call
requires `processor.runtime_stack_height_v1 = .ok height` with `height ≠ top`,
then `False`. Contrasts directly with `pool_sequence_no_double_spend_nonvacuous_f4_nested`. -/
theorem pass6_constant_stack_height_clash
    (pool : solana_pubkey.Pubkey)
    (infos : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (hProc : processor.process_instruction pool infos data = .ok (.Ok ()))
    (height top : Usize)
    (hNestedStack : processor.runtime_stack_height_v1 = .ok height)
    (hTop : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (hNe : height ≠ top) :
    False := by
  have hTopStack := processAt7_stackHeight_eq_top frozenSyscalls7 pool infos data top hTop hProc
  exact hNe (Result.ok_injective (hNestedStack.symm.trans hTopStack))

/-- Direct witness that `InvocationSyscalls7` allows distinct `Clock.slot`,
distinct `Rent`, and distinct top-level vs nested `stackHeight` simultaneously
in one Lean environment, whereas Pass 6's 0-arg `Clock.get` / `Rent.get`
constants collapse distinct slots/rents to `False`. -/
theorem multi_slot_clock_rent_consistent7
    (c1 c2 : solana_clock.Clock) (hSlotNe : c1.slot ≠ c2.slot)
    (r1 r2 : solana_rent.Rent) (hRentNe : r1 ≠ r2)
    (top : Usize) :
    (∃ env1 env2 envNested : InvocationSyscalls7,
      ∃ nestedHeight : Usize,
        env1.stackHeight = .ok top ∧
        env2.stackHeight = .ok top ∧
        envNested.stackHeight = .ok nestedHeight ∧
        nestedHeight ≠ top ∧
        env1.clock = .ok (.Ok c1) ∧
        env2.clock = .ok (.Ok c2) ∧
        env1.rent = .ok (.Ok r1) ∧
        env2.rent = .ok (.Ok r2)) ∧
    ¬ (solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok c1) ∧
       solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok c2)) ∧
    ¬ (solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r1) ∧
       solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r2)) := by
  let nestedHeight : Usize := if top = 2#usize then 3#usize else 2#usize
  have hNeTop : nestedHeight ≠ top := by
    dsimp only [nestedHeight]
    split
    · rename_i hEq; subst hEq; decide
    · rename_i hNe; exact Ne.symm hNe
  refine ⟨⟨{ stackHeight := .ok top, clock := .ok (.Ok c1), rent := .ok (.Ok r1) },
    { stackHeight := .ok top, clock := .ok (.Ok c2), rent := .ok (.Ok r2) },
    { stackHeight := .ok nestedHeight, clock := .ok (.Ok c2), rent := .ok (.Ok r2) },
    nestedHeight, rfl, rfl, rfl, hNeTop, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have hc : c1 = c2 := core.result.Result.Ok.inj (Result.ok_injective (h1.symm.trans h2))
    exact hSlotNe (congrArg solana_clock.Clock.slot hc)
  · rintro ⟨h1, h2⟩
    exact hRentNe (core.result.Result.Ok.inj (Result.ok_injective (h1.symm.trans h2)))


/-! ## 9. Ninth Pass (`gm-dsinv9`): Two-Master Sequence (SPL + Native SOL), Multi-Master Headline -/

/-- Physical account image `witnessEntry` assigns to an `AccountInfo`. -/
def entryImage (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (a : solana_account_info.AccountInfo) : account_write.AccountCopyV1 :=
  { copied_owner := a.owner
    copied_lamports := cellLamports a.lamports
    copied_data := ⟨cellBytes a.data⟩ }

/-- Combined entry state for two Pool runs on disjoint account sets: accounts of
run 1 take their `witnessEntry` image over `infos1`, every other key takes its
`witnessEntry` image over `infos2`. -/
def twoMasterEntry
    (infos1 infos2 : Slice solana_account_info.AccountInfo)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) : PhysicalAccountState := fun key =>
  if (∃ i a, Slice.index_usize infos1 i = .ok a ∧ a.key = key) then
    witnessEntry infos1 cellBytes cellLamports base key
  else
    witnessEntry infos2 cellBytes cellLamports base key

/-- **TWO-MASTER NON-VACUITY (RELATIVE; `gm-dsinv9`, Task 3)**.
Given TWO successful real entrypoint terminal runs `processor.process_instruction pool infosᵢ dataᵢ = .ok (.Ok ())`
(pre-allocated marker branch `created = none` for both), the first addressing master `m₁` (SPL Token prepare
plan `.Spl`), the second addressing master `m₂ ≠ m₁` (native-SOL prepare plan `.Native`), on DISJOINT account
sets, there is a concrete 2-transaction sequence `ts = [t₁, t₂]` (one committed spend each) satisfying EVERY
premise of the multi-master headline `PoolSeq4.pool_sequence_no_double_spend` (`TxClassDS8` for both
transactions), with `committedMasterNullifiers pool ts = [(m₁, n₁), (m₂, n₂)]`.

Premises specific to this witness (NOT premises of the headline): `hDisj` (the two runs' account keys are
pairwise distinct), `hFrame` (the logged effects of run 1, folded by the concrete post-state functions,
leave the keys of run 2's accounts unchanged), and the two real runs themselves. The real runs are
hypotheses, not exhibited values: the non-vacuity is therefore RELATIVE to the existence of two such
successful runs, as in the single-master witnesses of passes 5-8. -/
theorem two_master_sequence_nonvacuous
    (pool m1 m2 token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (base : account_write.AccountCopyV1)
    (hMasterNe : m1 ≠ m2)
    -- Run 1 (SPL Token master m1):
    (ix1 : solana_instruction.Instruction)
    (infos1 : Slice solana_account_info.AccountInfo)
    (inputs1 : pair_forest.TerminalInputsV1)
    (hProg1 : ix1.program_id = pool)
    (hLoad1 : pair_forest.load_terminal_inputs_v1 pool infos1 ix1.data.slice = .ok (.Ok inputs1))
    (hMaster1 : ∀ mAcc, Slice.index_usize infos1 0#usize = .ok mAcc → mAcc.key = m1)
    (hProc1 : processor.process_instruction pool infos1 ix1.data.slice = .ok (.Ok ()))
    (hSpl1 : ∃ rent layout ready p feePlan created r1,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      pair_forest.prepare_terminal_marker_v1 solana pool infos1 inputs1 rent () =
        .ok (.Ok (layout, ready, some (.Spl p), feePlan, created), r1))
    (hNoCreate1 : ∀ rent inputs layout ready plan feePlan created r1 pre,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
      pair_forest.load_terminal_inputs_v1 pool infos1 ix1.data.slice = .ok (.Ok inputs) →
      pair_forest.prepare_terminal_marker_v1 (logged solana) pool infos1 inputs rent ((), []) =
        .ok (.Ok (layout, ready, plan, feePlan, created), (r1, pre)) →
      created = none)
    -- Run 2 (native-SOL master m2):
    (ix2 : solana_instruction.Instruction)
    (infos2 : Slice solana_account_info.AccountInfo)
    (inputs2 : pair_forest.TerminalInputsV1)
    (hProg2 : ix2.program_id = pool)
    (hLoad2 : pair_forest.load_terminal_inputs_v1 pool infos2 ix2.data.slice = .ok (.Ok inputs2))
    (hMaster2 : ∀ mAcc, Slice.index_usize infos2 0#usize = .ok mAcc → mAcc.key = m2)
    (hProc2 : processor.process_instruction pool infos2 ix2.data.slice = .ok (.Ok ()))
    (hNative2 : ∃ rent layout ready wplan feePlan created r1,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      pair_forest.prepare_terminal_marker_v1 solana pool infos2 inputs2 rent () =
        .ok (.Ok (layout, ready, some (.Native wplan), feePlan, created), r1))
    (hNoCreate2 : ∀ rent inputs layout ready plan feePlan created r1 pre,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
      pair_forest.load_terminal_inputs_v1 pool infos2 ix2.data.slice = .ok (.Ok inputs) →
      pair_forest.prepare_terminal_marker_v1 (logged solana) pool infos2 inputs rent ((), []) =
        .ok (.Ok (layout, ready, plan, feePlan, created), (r1, pre)) →
      created = none)
    -- Witness-specific premises:
    (hDisj : ∀ i j a b, Slice.index_usize infos1 i = .ok a →
      Slice.index_usize infos2 j = .ok b → a.key ≠ b.key)
    (hFrame : ∀ out1, processTrace32 pool infos1 ix1.data.slice [] = .ok (.Ok (), out1) →
      ∀ j b, Slice.index_usize infos2 j = .ok b →
        fold32 idInvokePost idSignedPost idInvokePost concreteWritePost
          AspisContracts.concreteTransferLamportsPost
          (twoMasterEntry infos1 infos2 cellBytes cellLamports base) out1 b.key =
        twoMasterEntry infos1 infos2 cellBytes cellLamports base b.key) :
    ∃ (ts : List ObservedTransaction13)
      (before after : PhysicalAccountState)
      (createExecute : SignedCopyOneSemantics)
      (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
      (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
      (verifier : InvocationPostState)
      (execute : SignedCopyTwoSemantics)
      (writePost : WriteDataPostState)
      (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
      (n1 n2 : NullifierWords),
      Transactions13 ts before after ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute ∧
      AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned ∧
      AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed ∧
      AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
        (verifierInvocation VerifierAccepts response) ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame
        (verifierInvocation VerifierAccepts response) verifier ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute ∧
      AspisContracts.RuntimeCpi.poolFrame execute signed ∧
      AspisContracts.AccountWriteBoundary.poolWriteData writePost ∧
      AspisContracts.AccountWriteBoundary.poolFrame12 writePost ∧
      AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost ∧
      PoolCpiOwnerWriteRow pool unsigned signed verifier ∧
      (∀ t ∈ ts, TxClassDS8 pool cellBytes cellLamports createExecute
        unsigned signed verifier writePost lamportPost t) ∧
      ts.length = 2 ∧
      committedMasterNullifiers pool ts = [(m1, n1), (m2, n2)] := by
  obtain ⟨out1, clock1, rent1, layout1, ready1, plan1, feePlan1, created1, r11, pre1, n1,
    hRent1, hTr1, hRun1, hPrep1, hNull1, hUnique1⟩ :=
    process_instruction_terminal_unique_and_stages cellBytes hBorrowCarried hProg1 hLoad1 hProc1
  obtain ⟨out2, clock2, rent2, layout2, ready2, plan2, feePlan2, created2, r12, pre2, n2,
    hRent2, hTr2, hRun2, hPrep2, hNull2, hUnique2⟩ :=
    process_instruction_terminal_unique_and_stages cellBytes hBorrowCarried hProg2 hLoad2 hProc2
  obtain ⟨mAcc1, hIdx1⟩ := load_terminal_has_master_account pool infos1 ix1.data.slice inputs1 hLoad1
  obtain ⟨mAcc2, hIdx2⟩ := load_terminal_has_master_account pool infos2 ix2.data.slice inputs2 hLoad2
  have hKey1 : mAcc1.key = m1 := hMaster1 mAcc1 hIdx1
  have hKey2 : mAcc2.key = m2 := hMaster2 mAcc2 hIdx2
  let createExecute : SignedCopyOneSemantics := account_write.invoke_signed_copy_v1
  let unsigned : InvocationPostState := idInvokePost
  let signed : SignedInvocationPostState := idSignedPost
  let VerifierAccepts : VerifierAcceptance := fun _ _ _ => True
  let response : InvocationSemantics := fun ix' infos' _ => account_write.invoke_for_return_data_v1 ix' infos'
  let verifier : InvocationPostState := idInvokePost
  let execute : SignedCopyTwoSemantics := account_write.invoke_signed_copy_two_v1
  let writePost : WriteDataPostState := concreteWritePost
  let lamportPost : AspisRefine.NativeSol.TransferLamportsPostState := AspisContracts.concreteTransferLamportsPost
  let before0 : PhysicalAccountState := twoMasterEntry infos1 infos2 cellBytes cellLamports base
  let after1 : PhysicalAccountState := fold32 unsigned signed verifier writePost lamportPost before0 out1
  let after2 : PhysicalAccountState := fold32 unsigned signed verifier writePost lamportPost after1 out2
  let e1 : Execution21 := .call ix1 infos1 [] before0 after1 true (.atom before0 after1)
  let e2 : Execution21 := .call ix2 infos2 [] after1 after2 true (.atom after1 after2)
  let tx1 : Transaction21 :=
    { instructions := [e1], before := before0, entry := before0, tentative := after1,
      rolledBack := before0, committed := true }
  let tx2 : Transaction21 :=
    { instructions := [e2], before := after1, entry := after1, tentative := after2,
      rolledBack := after1, committed := true }
  let t1 : ObservedTransaction13 := (tx1, [])
  let t2 : ObservedTransaction13 := (tx2, [])
  -- entry images
  have hImg1 : ∀ i a, Slice.index_usize infos1 i = .ok a →
      before0 a.key = entryImage cellBytes cellLamports a := by
    intro i a ha
    have hex : ∃ i' a', Slice.index_usize infos1 i' = .ok a' ∧ a'.key = a.key := ⟨i, a, ha, rfl⟩
    change (if (∃ i' a', Slice.index_usize infos1 i' = .ok a' ∧ a'.key = a.key) then _ else _) = _
    rw [if_pos hex]
    exact witnessEntry_at eqRow infos1 hUnique1 cellBytes cellLamports base i a ha
  have hImg2 : ∀ j b, Slice.index_usize infos2 j = .ok b →
      after1 b.key = entryImage cellBytes cellLamports b := by
    intro j b hb
    have hFr := hFrame out1 hTr1 j b hb
    have hno : ¬ (∃ i' a', Slice.index_usize infos1 i' = .ok a' ∧ a'.key = b.key) := by
      rintro ⟨i', a', ha', hk⟩
      exact hDisj i' j a' b ha' hb hk
    show fold32 unsigned signed verifier writePost lamportPost before0 out1 b.key = _
    rw [hFr]
    change (if (∃ i' a', Slice.index_usize infos1 i' = .ok a' ∧ a'.key = b.key) then _ else _) = _
    rw [if_neg hno]
    exact witnessEntry_at eqRow infos2 hUnique2 cellBytes cellLamports base j b hb
  have hEO1 : EntryOwner8 infos1 e1.pre := by
    intro i a ha
    change a.owner = (before0 a.key).copied_owner
    rw [hImg1 i a ha]
    rfl
  have hED1 : AspisContracts.EntryData cellBytes infos1 e1 := by
    intro i a ha
    change cellBytes a.data = (before0 a.key).copied_data.deref
    rw [hImg1 i a ha]
    simp [entryImage, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hEL1 : AspisContracts.EntryLamports cellLamports infos1 e1 := by
    intro i a ha
    change cellLamports a.lamports = (before0 a.key).copied_lamports
    rw [hImg1 i a ha]
    rfl
  have hEO2 : EntryOwner8 infos2 e2.pre := by
    intro i a ha
    change a.owner = (after1 a.key).copied_owner
    rw [hImg2 i a ha]
    rfl
  have hED2 : AspisContracts.EntryData cellBytes infos2 e2 := by
    intro i a ha
    change cellBytes a.data = (after1 a.key).copied_data.deref
    rw [hImg2 i a ha]
    simp [entryImage, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hEL2 : AspisContracts.EntryLamports cellLamports infos2 e2 := by
    intro i a ha
    change cellLamports a.lamports = (after1 a.key).copied_lamports
    rw [hImg2 i a ha]
    rfl
  have hCV1 : ∀ rent', solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent') →
      TerminalCreationCopyVisible createExecute unsigned signed verifier writePost
        e1.pre pool infos1 ix1.data.slice rent' () := by
    intro rent' hRent' inputs' layout' ready' plan' feePlan' n' r1' pre' _ _ _ _ _ _ _ _ _ hLoad' hPrep' _ _ _
    have hNone := hNoCreate1 rent' inputs' layout' ready' plan' feePlan' (some n') r1' pre' hRent' hLoad' hPrep'
    cases hNone
  have hCV2 : ∀ rent', solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent') →
      TerminalCreationCopyVisible createExecute unsigned signed verifier writePost
        e2.pre pool infos2 ix2.data.slice rent' () := by
    intro rent' hRent' inputs' layout' ready' plan' feePlan' n' r1' pre' _ _ _ _ _ _ _ _ _ hLoad' hPrep' _ _ _
    have hNone := hNoCreate2 rent' inputs' layout' ready' plan' feePlan' (some n') r1' pre' hRent' hLoad' hPrep'
    cases hNone
  have hFaith1 : AspisContracts.RuntimeFaithfulPool33 frozenSyscalls7 pool infos1 ix1.data.slice
      unsigned signed verifier writePost lamportPost e1 :=
    pool_satisfier33 frozenSyscalls7 pool infos1 ix1.data.slice
      unsigned signed verifier writePost lamportPost before0 out1 ix1 [] hTr1
  have hFaith2 : AspisContracts.RuntimeFaithfulPool33 frozenSyscalls7 pool infos2 ix2.data.slice
      unsigned signed verifier writePost lamportPost e2 :=
    pool_satisfier33 frozenSyscalls7 pool infos2 ix2.data.slice
      unsigned signed verifier writePost lamportPost after1 out2 ix2 [] hTr2
  have hRC1 : RootClassDS8 pool cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost e1 :=
    RootClassDS8.poolRoot (PoolRootEntrypoint8.mk ix1 infos1 [] before0 after1 true (.atom before0 after1)
      frozenSyscalls7 rfl hProg1 hEO1 hED1 hEL1 hCV1 hProc1 hFaith1)
  have hRC2 : RootClassDS8 pool cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost e2 :=
    RootClassDS8.poolRoot (PoolRootEntrypoint8.mk ix2 infos2 [] after1 after2 true (.atom after1 after2)
      frozenSyscalls7 rfl hProg2 hEO2 hED2 hEL2 hCV2 hProc2 hFaith2)
  have hTC1 : TxClassDS8 pool cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t1 := by
    refine TxClassDS8.committed system rfl ⟨systemId, fun _ => ⟨rfl, Or.inl rfl⟩⟩
      (Thread21.cons e1 [] before0 after1 rfl (Thread21.nil after1)) ?_ ?_
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact rfl
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact hRC1
  have hTC2 : TxClassDS8 pool cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t2 := by
    refine TxClassDS8.committed system rfl ⟨systemId, fun _ => ⟨rfl, Or.inl rfl⟩⟩
      (Thread21.cons e2 [] after1 after2 rfl (Thread21.nil after2)) ?_ ?_
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact rfl
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact hRC2
  have hR1 : rootMasterNullifier pool e1 = some (m1, n1) := by
    rw [← hKey1]; exact rootMasterNullifier_of_call hProg1 hIdx1 hLoad1 hNull1
  have hR2 : rootMasterNullifier pool e2 = some (m2, n2) := by
    rw [← hKey2]; exact rootMasterNullifier_of_call hProg2 hIdx2 hLoad2 hNull2
  refine ⟨[t1, t2], before0, after2, createExecute, unsigned, signed, VerifierAccepts, response,
    verifier, execute, writePost, lamportPost, n1, n2,
    ⟨rfl, rfl, rfl⟩,
    fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ => rfl,
    concrete_verifierBoundary,
    fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ => rfl,
    concreteWritePost_writeBoundary,
    concreteWritePost_writeFrame,
    AspisContracts.transferLamportsPoolFnV2_satisfier,
    fun _ _ _ _ _ => ⟨fun _ => ⟨rfl, rfl, Nat.le_refl _⟩,
      fun _ _ => ⟨rfl, rfl, Nat.le_refl _⟩, fun _ => ⟨rfl, rfl, Nat.le_refl _⟩⟩,
    ?_, rfl, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hTC1
    · exact hTC2
  · simp [committedMasterNullifiers, committedNullifiersMulti, rootsNullifiers, t1, t2, tx1, tx2,
      hR1, hR2]

/-- Direct instantiation of the multi-master headline `PoolSeq4.pool_sequence_no_double_spend` on the
two-master witness: every master's committed nullifier list is duplicate-free and occupied in `after`;
the global `(master, nullifier)` list `[(m₁,n₁),(m₂,n₂)]` is duplicate-free. -/
theorem two_master_sequence_instantiated
    (pool m1 m2 token system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hCodecBridge : PoolVerifierCodecBridge)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (base : account_write.AccountCopyV1)
    (hMasterNe : m1 ≠ m2)
    (ix1 : solana_instruction.Instruction)
    (infos1 : Slice solana_account_info.AccountInfo)
    (inputs1 : pair_forest.TerminalInputsV1)
    (hProg1 : ix1.program_id = pool)
    (hLoad1 : pair_forest.load_terminal_inputs_v1 pool infos1 ix1.data.slice = .ok (.Ok inputs1))
    (hMaster1 : ∀ mAcc, Slice.index_usize infos1 0#usize = .ok mAcc → mAcc.key = m1)
    (hProc1 : processor.process_instruction pool infos1 ix1.data.slice = .ok (.Ok ()))
    (hSpl1 : ∃ rent layout ready p feePlan created r1,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      pair_forest.prepare_terminal_marker_v1 solana pool infos1 inputs1 rent () =
        .ok (.Ok (layout, ready, some (.Spl p), feePlan, created), r1))
    (hNoCreate1 : ∀ rent inputs layout ready plan feePlan created r1 pre,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
      pair_forest.load_terminal_inputs_v1 pool infos1 ix1.data.slice = .ok (.Ok inputs) →
      pair_forest.prepare_terminal_marker_v1 (logged solana) pool infos1 inputs rent ((), []) =
        .ok (.Ok (layout, ready, plan, feePlan, created), (r1, pre)) →
      created = none)
    (ix2 : solana_instruction.Instruction)
    (infos2 : Slice solana_account_info.AccountInfo)
    (inputs2 : pair_forest.TerminalInputsV1)
    (hProg2 : ix2.program_id = pool)
    (hLoad2 : pair_forest.load_terminal_inputs_v1 pool infos2 ix2.data.slice = .ok (.Ok inputs2))
    (hMaster2 : ∀ mAcc, Slice.index_usize infos2 0#usize = .ok mAcc → mAcc.key = m2)
    (hProc2 : processor.process_instruction pool infos2 ix2.data.slice = .ok (.Ok ()))
    (hNative2 : ∃ rent layout ready wplan feePlan created r1,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) ∧
      pair_forest.prepare_terminal_marker_v1 solana pool infos2 inputs2 rent () =
        .ok (.Ok (layout, ready, some (.Native wplan), feePlan, created), r1))
    (hNoCreate2 : ∀ rent inputs layout ready plan feePlan created r1 pre,
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
      pair_forest.load_terminal_inputs_v1 pool infos2 ix2.data.slice = .ok (.Ok inputs) →
      pair_forest.prepare_terminal_marker_v1 (logged solana) pool infos2 inputs rent ((), []) =
        .ok (.Ok (layout, ready, plan, feePlan, created), (r1, pre)) →
      created = none)
    (hDisj : ∀ i j a b, Slice.index_usize infos1 i = .ok a →
      Slice.index_usize infos2 j = .ok b → a.key ≠ b.key)
    (hFrame : ∀ out1, processTrace32 pool infos1 ix1.data.slice [] = .ok (.Ok (), out1) →
      ∀ j b, Slice.index_usize infos2 j = .ok b →
        fold32 idInvokePost idSignedPost idInvokePost concreteWritePost
          AspisContracts.concreteTransferLamportsPost
          (twoMasterEntry infos1 infos2 cellBytes cellLamports base) out1 b.key =
        twoMasterEntry infos1 infos2 cellBytes cellLamports base b.key) :
    ∃ (ts : List ObservedTransaction13) (after : PhysicalAccountState) (n1 n2 : NullifierWords),
      committedMasterNullifiers pool ts = [(m1, n1), (m2, n2)] ∧
      (committedMasterNullifiers pool ts).Nodup ∧
      (∀ p ∈ committedMasterNullifiers pool ts, Occupied pool after (markerKey pool p.1 p.2)) ∧
      committedNullifiersForMaster pool m1 ts = [n1] ∧
      committedNullifiersForMaster pool m2 ts = [n2] := by
  obtain ⟨ts, before, after, createExecute, unsigned, signed, VerifierAccepts, response,
    verifier, execute, writePost, lamportPost, n1, n2, hThread, hCreateB, hUFrame, hSFrame,
    hCFrame, hVerB, hVerFrame, hB, hFrame', hWB, hWF, hLB, hOwner, hClasses, _, hNulls⟩ :=
    two_master_sequence_nonvacuous pool m1 m2 token system systemId tokenId hPoolNeSys hPoolNeTok
      eqRow cellBytes hBorrowCarried cellLamports base hMasterNe ix1 infos1 inputs1 hProg1 hLoad1
      hMaster1 hProc1 hSpl1 hNoCreate1 ix2 infos2 inputs2 hProg2 hLoad2 hMaster2 hProc2 hNative2
      hNoCreate2 hDisj hFrame
  have hRes := pool_sequence_no_double_spend pool token system ts before after hThread
    systemId tokenId hPoolNeSys hPoolNeTok hCodecBridge eqRow bytesRow clone metas builders
    createExecute hCreateB unsigned signed createMeta allocateMeta assignMeta transferMeta
    hUFrame hSFrame hCFrame VerifierAccepts response verifier hVerB hVerFrame execute hB hFrame'
    writePost hWB hWF lamportPost hLB hOwner cellBytes hBorrowCarried cellLamports hLamportsCarried
    hClasses
  refine ⟨ts, after, n1, n2, hNulls, ?_, ?_, ?_, ?_⟩
  · exact hRes.2.1
  · exact hRes.2.2
  · rw [committedNullifiersForMaster_eq_proj, hNulls]
    show List.filterMap (fun p => if p.1 = m1 then some p.2 else none) [(m1, n1), (m2, n2)] = [n1]
    simp [List.filterMap, hMasterNe, hMasterNe.symm]
  · rw [committedNullifiersForMaster_eq_proj, hNulls]
    show List.filterMap (fun p => if p.1 = m2 then some p.2 else none) [(m1, n1), (m2, n2)] = [n2]
    simp [List.filterMap, hMasterNe, hMasterNe.symm]

#print axioms concreteWritePost_writeBoundary
#print axioms concreteWritePost_writeFrame
#print axioms concrete_verifierBoundary
#print axioms pool_sequence_no_double_spend_nonvacuous
#print axioms pool_sequence_no_double_spend_nonvacuous_any
#print axioms pool_sequence_no_double_spend_nonvacuous_native
#print axioms same_tx_double_spend_aborts_nonvacuous
#print axioms carried_borrow_changing_state_consistent
#print axioms pool_sequence_no_double_spend_instantiated
#print axioms pool_sequence_no_double_spend_instantiated_native
#print axioms same_tx_double_spend_aborts_instantiated
#print axioms pool_sequence_no_double_spend_nonvacuous_f4_nested
#print axioms pool_sequence_no_double_spend_instantiated_f4_nested
#print axioms pass6_constant_stack_height_clash
#print axioms multi_slot_clock_rent_consistent7
#print axioms two_master_sequence_nonvacuous
#print axioms two_master_sequence_instantiated

end AspisSequenceInvariants.NonVacuity5
end
