import AspisMarkerFullFold33
import AspisStateMarkerAdmission
import AspisStateFreshExclusion6
import AspisVaultWriteTerminal6
import contracts.EntryData
import AspisBorrowCarriedRead1
import PoolNativeLamportBounds32

/-!
Carried-borrow (`PoolBorrowCarried` + `EntryData`), carried-lamports
(`PoolLamportsCarried` + `EntryLamports`), and per-root copy-one
(`TerminalCreationCopyVisible`) replacements for the single-snapshot
`poolTryBorrowDataBytes` and all-`before` `copyOneState` lemmas, restated over
the extended native-SOL log `Combined32.run32` / `Faithful32.fold32` /
`AspisContracts.RuntimeFaithful32` and adopted
`AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisSequenceInvariants.CarriedBorrow

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.State AspisRefine.State.MarkerSize32 AspisRefine.State.MarkerFold33
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.VaultConfig.Write6
open AspisSequenceInvariants.NativeBounds32

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Per-Account Carried-Borrow Lemmas (from `PoolBorrowCarried` + `EntryData`) -/

/-- Carried-borrow version of `AspisRefine.Pool.account_data_length`:
reads `account`'s data length via `PoolBorrowCarried cellBytes` and the
per-account cell equation `cellBytes account.data = (before account.key).copied_data.deref`
(supplied by `EntryData` at the account's slice index). -/
theorem account_data_length_carried
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (account : solana_account_info.AccountInfo)
    (hCell : cellBytes account.data = (before account.key).copied_data.deref)
    (len : Usize)
    (h : pair_forest.account_data_len_v1 account = .ok (.Ok len)) :
    len.val = (before account.key).copied_data.deref.val.length := by
  unfold pair_forest.account_data_len_v1 at h
  obtain ⟨⟨res, back⟩, hb, h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err e => simp at h
  | Ok guard =>
    obtain ⟨bytes, hd, h⟩ := bind_ok_inv _ _ _ h
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    have hbytes := (carried account guard back bytes hb hd).trans hCell
    rw [← he]
    simp only [hbytes, Slice.len, Usize.ofNatCore_val_eq]

/-- Carried-borrow version of `AspisRefine.State.MarkerSize32.populated_account`. -/
theorem populated_account_carried
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (hCell : cellBytes account.data = (before account.key).copied_data.deref)
    (h : nullifier.classify_nullifier_marker_account_v1 program account =
      .ok (.Ok .PopulateProgramOwnedZeroed)) :
    account.owner = program ∧ (before account.key).copied_data.deref.val.length = 208 := by
  unfold nullifier.classify_nullifier_marker_account_v1 at h
  rw [eqRow] at h
  accepted_steps h
  all_goals
    first
    | (solve | exfalso; simp_all)
    | (constructor
       · simp_all
       · have bytes := (carried account _ _ _ (by assumption) (by assumption)).trans hCell
         rw [← bytes]
         simp_all [Slice.len,
           aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES])

/-- Carried-borrow version of `AspisRefine.State.classifier_excludes_occupied`. -/
theorem classifier_excludes_occupied_carried
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (state : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (ownerRead : account.owner = (state account.key).copied_owner)
    (hCell : cellBytes account.data = (state account.key).copied_data.deref)
    (preparation : nullifier.NullifierMarkerPreparationV1)
    (accepted : nullifier.classify_nullifier_marker_account_v1 program account =
      .ok (.Ok preparation)) :
    ¬ Occupied program state account.key := by
  rintro ⟨owned, nonzero⟩
  have owner : account.owner = program := ownerRead.trans owned
  unfold nullifier.classify_nullifier_marker_account_v1 at accepted
  rw [eqRow account.owner program] at accepted
  simp only [owner, decide_true] at accepted
  accepted_steps accepted
  all_goals
    first
    | (exfalso; solve | simp_all only [Result.ok.injEq, Bool.true_eq_false])
    | (have bytes := (carried account _ _ _ (by assumption) (by assumption)).trans hCell
       simp_all only [Result.ok.injEq, Bool.false_eq_true])

/-- Carried-borrow version of `AspisRefine.State.Runtime6.fresh_plan_excludes_occupied`. -/
theorem fresh_plan_excludes_occupied_carried
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (state : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (ownerRead : account.owner = (state account.key).copied_owner)
    (hCell : cellBytes account.data = (state account.key).copied_data.deref)
    (expected : solana_pubkey.Pubkey) (bytes : Usize)
    (preparation : processor.FreshPdaPreparationV1)
    (accepted : processor.plan_fresh_program_pda account program expected bytes =
      .ok (.Ok preparation)) :
    ¬ Occupied program state account.key := by
  rintro ⟨owned, nonzero⟩
  have owner : account.owner = program := ownerRead.trans owned
  unfold processor.plan_fresh_program_pda at accepted
  rw [eqRow account.owner program] at accepted
  simp only [owner, decide_true] at accepted
  accepted_steps accepted
  all_goals
    first
    | (exfalso; solve | simp_all only [Result.ok.injEq, Bool.true_eq_false])
    | (have b := (carried account _ _ _ (by assumption) (by assumption)).trans hCell
       simp_all only [Result.ok.injEq, Bool.false_eq_true])

/-! ## 2. Per-Root Copy-One Visibility (Eliminating `copyOneState`'s `∀ before` Quantifier) -/

/-- Per-root occurrence specialization of adopted `copyOneState` (no `∀ before`
quantifier): for THIS terminal root's actual creation call list `pre` in
`prepare_terminal_marker_v1`, if `pre = initCalls ++ [.invoke_signed_copy_v1 ... (.Ok copy)]`,
then `signed` applied to the actual fold predecessor
`fold unsigned signed verifier writePost before (initCalls.map Entry.pool)`
returns `copy` at `account.key`.

Strictly weaker than adopted `AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState`
(see `TerminalCreationCopyVisible.of_copyOneState`); adds NO new runtime contract
and eliminates the `∀ before` clash with `PoolCpiOwnerWriteRow` on `created = some n`. -/
def TerminalCreationCopyVisible
    (execute : SignedCopyOneSemantics)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) : Prop :=
  ∀ (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
    (n : Usize) (r1 : processor.SolanaPoolCpiRuntimeV1)
    (pre initCalls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (rIn rOut : processor.SolanaPoolCpiRuntimeV1)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (copy : account_write.AccountCopyV1) (account : solana_account_info.AccountInfo),
    pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) →
    pair_forest.prepare_terminal_marker_v1 (logged solana) program accounts inputs rent (runtime, []) =
      .ok (.Ok (layout, ready, plan, feePlan, some n), (r1, pre)) →
    pre = initCalls ++ [.invoke_signed_copy_v1 rIn rOut ix infos seeds index (.Ok copy)] →
    execute ix infos seeds index = .ok (.Ok copy) →
    Slice.index_usize infos index = .ok account →
    signed ix infos seeds
      (fold unsigned signed verifier writePost before (initCalls.map Entry.pool)) account.key = copy

theorem TerminalCreationCopyVisible.of_copyOneState
    {execute : SignedCopyOneSemantics}
    {unsigned : InvocationPostState} {signed : SignedInvocationPostState}
    {verifier : InvocationPostState} {writePost : WriteDataPostState}
    {before : PhysicalAccountState}
    {program : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent}
    {runtime : processor.SolanaPoolCpiRuntimeV1}
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute signed) :
    TerminalCreationCopyVisible execute unsigned signed verifier writePost
      before program accounts data rent runtime :=
  fun _ _ _ _ _ _ _ _ _ _ _ ix infos seeds index copy account _ _ _ hExec hIdx =>
    visible ix infos seeds index copy account _ hExec hIdx

theorem seed_log_copy_at
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (copy : account_write.AccountCopyV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (trace : LoggedSeedCalls solana payer account base system seed size owner seeds runtime copy after calls)
    (before : PhysicalAccountState)
    (hCopy : ∀ initCalls rIn rOut ix infos seeds' index,
      calls = initCalls ++ [.invoke_signed_copy_v1 rIn rOut ix infos seeds' index (.Ok copy)] →
      execute ix infos seeds' index = .ok (.Ok copy) →
      Slice.index_usize infos index = .ok account →
      signed ix infos seeds'
        (fold unsigned signed verifier writePost before (initCalls.map Entry.pool)) account.key = copy) :
    fold unsigned signed verifier writePost before (calls.map Entry.pool) account.key = copy := by
  have index : Slice.index_usize (seedCreationInfos payer account base system) 1#usize = .ok account := by
    simp [seedCreationInfos, Array.to_slice, Array.make, Slice.index_usize, Slice.from_val]
  have copyCall : ∀ r s i,
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1
        r i (seedCreationInfos payer account base system) (seedCreationSeeds seeds) 1#usize =
        .ok (.Ok copy, s) →
      execute i (seedCreationInfos payer account base system) (seedCreationSeeds seeds)
        1#usize = .ok (.Ok copy) := by
    intro r s i hc
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 at hc
    obtain ⟨answer, ha, he⟩ := bind_ok_inv _ _ _ hc
    have he := congrArg Prod.fst (Result.ok_injective he)
    simp only at he
    rw [he, boundary] at ha
    exact ha
  match runtime, after, calls, trace with
  | _, _, _, .create r s _ _ i _ call =>
    exact hCopy [] r s i _ _ 1#usize rfl (copyCall r s i call) index
  | _, _, _, .allocate r m s _ a i _ _ _ call =>
    have hEq := hCopy [.invoke_signed r m a (seedCreationInfos payer account base system)
        (seedCreationSeeds seeds) (.Ok ())] m s i _ _ 1#usize rfl (copyCall m s i call) index
    simpa [fold, List.map, List.foldl, effect, poolEffect] using hEq
  | _, _, _, .fundAllocate r f a s _ _ t al i _ _ _ _ _ call =>
    have hEq := hCopy
      [.invoke r f t (seedCreationInfos payer account base system) (.Ok ()),
       .invoke_signed f a al (seedCreationInfos payer account base system)
         (seedCreationSeeds seeds) (.Ok ())] a s i _ _ 1#usize rfl (copyCall a s i call) index
    simpa [fold, List.map, List.foldl, effect, poolEffect] using hEq

theorem created_marker_log_fields_carried
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (before : PhysicalAccountState)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (n : Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged solana)
      (runtime, []) program master seeds account payer system planned rent =
      .ok (.Ok (ready, some n), (after, calls)))
    (hCopy : ∀ initCalls rIn rOut ix infos seeds' index copy,
      calls = initCalls ++ [.invoke_signed_copy_v1 rIn rOut ix infos seeds' index (.Ok copy)] →
      execute ix infos seeds' index = .ok (.Ok copy) →
      Slice.index_usize infos index = .ok account →
      signed ix infos seeds'
        (fold unsigned signed verifier writePost before (initCalls.map Entry.pool)) account.key = copy) :
    let state := fold unsigned signed verifier writePost before (calls.map Entry.pool)
    (state account.key).copied_owner = program ∧
    (state account.key).copied_data.deref.val.length = 208 ∧ n.val = 208 := by
  obtain ⟨_, hn | ⟨seed, copy, hcall, hcreated, preparation, hcheck, hne⟩⟩ :=
    marker_creation_result (logged solana) (runtime, []) (after, calls) program master
      account payer system seeds planned ready rent (some n) h
  · cases hn.1
  · have hp : preparation = .PopulateProgramOwnedZeroed := by
      cases preparation <;>
        simp_all [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1.eq,
          nullifier.NullifierMarkerPreparationV1.read_discriminant]
    subst preparation
    obtain ⟨owner, length⟩ := populated_copy eqRow program account copy hcheck
    obtain ⟨recorded, he, trace⟩ := seed_creation_log solana clone payer account master system seed
      _ program seeds rent (runtime, []) (after, calls) copy hcall
    simp only [List.nil_append] at he
    dsimp only
    rw [he]
    rw [seed_log_copy_at execute boundary unsigned signed verifier writePost
      payer account master system seed _ program seeds runtime after copy recorded trace before
      (fun initCalls rIn rOut ix infos seeds' index hEq hExec hIdx =>
        hCopy initCalls rIn rOut ix infos seeds' index copy (he.trans hEq) hExec hIdx)]
    have he' := Option.some.inj hcreated
    have hn' := congrArg UScalar.val he'
    refine ⟨owner, length, ?_⟩
    have hn'' : n.val = copy.copied_data.deref.val.length := by
      simpa [alloc.vec.Vec.len, alloc.vec.Vec.deref, Slice.len] using hn'
    exact hn''.trans length

theorem marker_log_fields_carried
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (before : PhysicalAccountState)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (hCell : cellBytes account.data = (before account.key).copied_data.deref)
    (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged solana)
      (runtime, []) program master seeds account payer system planned rent =
      .ok (.Ok (ready, created), (after, calls)))
    (hCopy : ∀ n, created = some n →
      ∀ initCalls rIn rOut ix infos seeds' index copy,
        calls = initCalls ++ [.invoke_signed_copy_v1 rIn rOut ix infos seeds' index (.Ok copy)] →
        execute ix infos seeds' index = .ok (.Ok copy) →
        Slice.index_usize infos index = .ok account →
        signed ix infos seeds'
          (fold unsigned signed verifier writePost before (initCalls.map Entry.pool)) account.key = copy) :
    let state := fold unsigned signed verifier writePost before (calls.map Entry.pool)
    (state account.key).copied_data.deref.val.length = 208 ∧
    (∀ n, created = some n → n.val = 208) ∧
    (created = none → state = before ∧ account.owner = program) ∧
    (created ≠ none → (state account.key).copied_owner = program) := by
  dsimp only
  cases hc : created with
  | none =>
    rw [hc] at h
    obtain ⟨_, hn | ⟨seed, copy, hcall, hcreated, rest⟩⟩ :=
      marker_creation_result (logged solana) (runtime, []) (after, calls) program master
        account payer system seeds planned ready rent none h
    · have hl := congrArg Prod.snd hn.2
      dsimp only at hl
      rw [hl]
      have classifier := no_creation_recheck (logged solana) (runtime, []) (after, calls)
        program master account payer system seeds planned ready rent h
      obtain ⟨owner, length⟩ := populated_account_carried eqRow cellBytes carried before program account hCell classifier
      exact ⟨length, by simp, fun _ => ⟨rfl, owner⟩, by simp⟩
    · cases hcreated
  | some n =>
    rw [hc] at h
    obtain ⟨owner, length, hn⟩ := created_marker_log_fields_carried eqRow clone execute boundary
      unsigned signed verifier writePost before runtime after calls program master
      account payer system seeds planned ready rent n h (hCopy n hc)
    exact ⟨length, fun m hm => (Option.some.inj hm) ▸ hn, by simp, fun _ => owner⟩

/-! ## 3. Carried-Borrow + Extended-Log `full_fold_marker` and `root_marker_size` (SPL + Native SOL) -/

private theorem usize_wrapping_add_small_val (a b : Usize) (ha : a.val ≤ 12) (hb : b.val ≤ 2) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  have hlt : a.val + b.val < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  change (a.bv + b.bv).toNat = a.bv.toNat + b.bv.toNat
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt hlt

private theorem load_terminal_withdrawal_of_native_plan
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (master : solana_account_info.AccountInfo) (token_start : Usize)
    (is_native : Bool) (rent : solana_rent.Rent)
    (wp : vault.NativeWithdrawalTransferPlanV1)
    (hload : pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs))
    (hPlanW : pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master
      inputs.request token_start inputs.hints is_native rent = .ok (.Ok (some (.Native wp)))) :
    inputs.withdrawal = true := by
  have hPub : ∃ pub, inputs.request.public = .Withdrawal pub := by
    cases hP : inputs.request.public with
    | PrivateTransfer pub =>
      have hNone := AspisRefine.NativeSol.plan_terminal_withdrawal_private_spec program accounts master
        inputs.master inputs.request token_start inputs.hints is_native rent (some (.Native wp)) pub hP hPlanW
      cases hNone
    | Withdrawal pub => exact ⟨pub, rfl⟩
  obtain ⟨pub, hP⟩ := hPub
  unfold pair_forest.load_terminal_inputs_v1 at hload
  accepted_steps hload
  all_goals
    try (replace hload := core.result.Result.Ok.inj (Result.ok_injective hload))
    rw [← hload] at hP ⊢
    try (dsimp only at hP ⊢; first | rfl | cases hP)

/-- Carried-borrow + per-root copy-one + extended-log (`Combined32.run32` / `Faithful32.fold32`)
version of `AspisMarkerFullFold33.full_fold_marker`, covering BOTH SPL and Native-SOL terminal runs. -/
theorem full_fold_marker_carried
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (invoke : InvocationSemantics) (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (before : PhysicalAccountState)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lamportsCarried : ∀ i a lam, Slice.index_usize accounts i = .ok a →
      solana_account_info.AccountInfo.impl.lamports a = .ok lam → lam = cellLamports a.lamports)
    (entryData : ∀ i a, Slice.index_usize accounts i = .ok a →
      cellBytes a.data = (before a.key).copied_data.deref)
    (entryLamports : ∀ i a, Slice.index_usize accounts i = .ok a →
      cellLamports a.lamports = (before a.key).copied_lamports)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (createVisible : TerminalCreationCopyVisible createExecute unsigned signed verifier writePost
      before program accounts data rent runtime)
    (out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : run32 solana program accounts data slot rent runtime [] = .ok ((.Ok (), after), out)) :
    ∃ (layout : pair_forest.PairForestSpendLayoutV1) (account : solana_account_info.AccountInfo)
      (markerImage : Array U8 208#usize) (priorLog : List (Entry32 processor.SolanaPoolCpiRuntimeV1)),
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      out = priorLog ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImage) (.Ok ())] ∧
      (fold32 unsigned signed verifier writePost lamportPost before priorLog account.key).copied_data.deref.val.length = 208 ∧
      (fold32 unsigned signed verifier writePost lamportPost before out account.key).copied_data.deref.val.length = 208 ∧
      ((before account.key).copied_owner = account.owner →
        (fold32 unsigned signed verifier writePost lamportPost before out account.key).copied_owner = program) := by
  obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, r2, verified, host1, settlementMaster,
    image, l1, l2, l3, l4, hload, hp32, hv32, hMaster0, hs32, hf32, _, hw32⟩ :=
    run32_stages solana program accounts data slot rent runtime after out h
  -- Stage 1: prepare
  obtain ⟨l1_30, hp30, hl1⟩ := liftTrace30_inv _ [] l1 _ hp32
  simp only [List.nil_append] at hl1
  unfold prepareTrace at hp30
  obtain ⟨pre, hprep, hl1_30⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
  simp only [List.nil_append] at hl1_30
  obtain ⟨master, is_native, ma, payer, system, planned, hm, _, hma, hpayer, hsystem, hplan, hmake⟩ :=
    prepare_terminal_creation_exact (logged solana) program accounts inputs rent (runtime, []) (r1, pre)
      layout ready plan feePlan created hprep
  obtain ⟨master', is_native_p, hm', _, hPlanW, hPlanF⟩ :=
    prepare_terminal_plans_exact (logged solana) program accounts inputs rent (runtime, []) (r1, pre)
      layout ready plan feePlan created hprep
  have hMasterEq : master' = master := Result.ok_injective (hm'.symm.trans hm)
  subst master'
  obtain ⟨is_native', _, hLayout⟩ := prepare_layout_call (logged solana) program accounts inputs rent
    (runtime, []) (r1, pre) layout ready plan feePlan created hprep
  obtain ⟨hunique, hmarker, hpayerIndex, htoken, pageShape⟩ :=
    spend_layout_checks program accounts inputs.lane inputs.withdrawal inputs.has_fee is_native' inputs.hints layout hLayout
  have unique (i j : Usize) (a b : solana_account_info.AccountInfo)
      (ha : Slice.index_usize accounts i = .ok a) (hb : Slice.index_usize accounts j = .ok b)
      (hne : i.val ≠ j.val) : a.key ≠ b.key :=
    unique_accounts_disjoint eqRow accounts hunique i j a b
      (fun he => hne (congrArg UScalar.val he)) ha hb
  obtain ⟨markerLength, shortcut, existing, createdOwner⟩ := marker_log_fields_carried eqRow clone createExecute
    createBoundary unsigned signed verifier writePost before cellBytes carried runtime r1 pre
    program master ma payer system (entryData layout.marker_index ma hma)
    (terminalMarkerSeeds inputs) planned ready rent created hmake
    (fun n hcn initCalls rIn rOut ix infos seeds' index copy hPreEq hExec hIdx =>
      createVisible inputs layout ready plan feePlan n r1 pre initCalls rIn rOut ix infos seeds' index copy ma
        hload (hcn ▸ hprep) hPreEq hExec hIdx)
  have creationFrame := marker_log_frame clone createMeta allocateMeta assignMeta transferMeta createExecute
    createBoundary signed unsigned unsignedFrame signedFrame createFrame verifier writePost before
    runtime r1 pre program master ma payer system (terminalMarkerSeeds inputs) planned ready rent created hmake
  -- State after l1 equals 30-fold on pre.map Entry.pool
  have hSt1 : fold32 unsigned signed verifier writePost lamportPost before l1 =
      fold unsigned signed verifier writePost before (pre.map Entry.pool) := by
    rw [hl1, fold32_map_liftEntry30, hl1_30]
  -- Stage 2: verify
  obtain ⟨l2_30, hv30, hl2⟩ := liftTrace30_inv _ l1 l2 _ hv32
  have hver0 := verifier_fold metas invoke verifierBoundary unsigned signed verifier writePost verifierFrame
    (fold32 unsigned signed verifier writePost lamportPost before l1)
    program accounts inputs layout slot () host1 verified [] l2_30 hv30
  have hSt2 : fold32 unsigned signed verifier writePost lamportPost before l2 =
      fold unsigned signed verifier writePost before (pre.map Entry.pool) := by
    rw [hl2, fold32_append, fold32_map_liftEntry30, hver0]
    exact hSt1
  have hs12 : layout.token_start.val ≤ 12 := by omega
  have hBeforeAt2 (i : Usize) (a : solana_account_info.AccountInfo)
      (hi : i.val ≥ layout.token_start.val) (ha : Slice.index_usize accounts i = .ok a) :
      fold32 unsigned signed verifier writePost lamportPost before l2 a.key = before a.key := by
    rw [hSt2]
    exact creationFrame a.key
      (unique i layout.payer_index a payer ha hpayer (by omega))
      (unique i layout.marker_index a ma ha hma (by omega))
  -- Stage 3: settle withdrawal (SPL, Native, or none)
  have hSettle3 :
      (∀ (i : Usize) (a : solana_account_info.AccountInfo), i.val < layout.token_start.val →
        Slice.index_usize accounts i = .ok a →
        fold32 unsigned signed verifier writePost lamportPost before l3 a.key =
          fold unsigned signed verifier writePost before (pre.map Entry.pool) a.key) ∧
      (∀ (wp : vault.NativeWithdrawalTransferPlanV1), plan = some (.Native wp) →
        ∃ va da,
          Slice.index_usize accounts layout.token_start = .ok va ∧
          Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok da ∧
          (fold32 unsigned signed verifier writePost lamportPost before l3 va.key).copied_lamports.val + wp.amount.val =
            (before va.key).copied_lamports.val ∧
          (∀ k, k ≠ va.key → k ≠ da.key →
            fold32 unsigned signed verifier writePost lamportPost before l3 k =
              fold32 unsigned signed verifier writePost lamportPost before l2 k)) := by
    cases hpl : plan with
    | none =>
      rw [hpl] at hs32
      obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts settlementMaster layout.token_start l2 l3 hs32
      refine ⟨fun i a _ _ => by rw [hl3, hSt2], fun _ hbad => by cases hbad⟩
    | some twpv =>
      cases twpv with
      | Spl sp =>
        rw [hpl] at hs32 hplan
        obtain ⟨l3_30, hs30, hl3⟩ := liftTrace30_inv _ l2 l3 _ hs32
        unfold settleTrace at hs30
        obtain ⟨post, hsettle, hl3_30⟩ := collect_inv _ Entry.pool [] l3_30 _ _ hs30
        simp only [List.nil_append] at hl3_30
        have settleFrame := settlement_prefix_frame eqRow metas execute boundary unsigned signed verifier
          writePost frame (fold32 unsigned signed verifier writePost lamportPost before l2) r1 r2
          program accounts inputs master settlementMaster layout.token_start is_native rent
          (some (.Spl sp)) hunique hplan post hsettle
        refine ⟨fun i a hi ha => ?_, fun _ hbad => by cases hbad⟩
        rw [hl3, fold32_append, fold32_map_liftEntry30, hl3_30, settleFrame i a hi ha, hSt2]
      | Native wp =>
        rw [hpl] at hs32 hPlanW
        obtain ⟨_, va, da, hva, hda, htr, hl3⟩ :=
          settleTrace32_native_inv solana r1 r2 accounts settlementMaster layout.token_start wp l2 l3 hs32
        obtain ⟨_, va', da', hva', hda', hNe, hVLam, hDLam, hSub, hAdd⟩ :=
          plan_withdrawal_native_bounds eqRow program accounts master inputs.master inputs.request
            layout.token_start inputs.hints is_native_p rent wp hPlanW
        have hVaEq : va' = va := Result.ok_injective (hva'.symm.trans hva)
        have hDaEq : da' = da := Result.ok_injective (hda'.symm.trans hda)
        subst va'; subst da'
        have hI1 : (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 :=
          usize_wrapping_add_small_val layout.token_start 1#usize hs12 (by decide)
        have hSt2V := hBeforeAt2 layout.token_start va (Nat.le_refl _) hva
        have hSt2D := hBeforeAt2 (Std.Usize.wrapping_add layout.token_start 1#usize) da (by omega) hda
        have hVLamEq : wp.vault_before = (before va.key).copied_lamports :=
          (lamportsCarried layout.token_start va wp.vault_before hva hVLam).trans (entryLamports layout.token_start va hva)
        have hDLamEq : wp.destination_before = (before da.key).copied_lamports :=
          (lamportsCarried (Std.Usize.wrapping_add layout.token_start 1#usize) da wp.destination_before hda hDLam).trans
            (entryLamports (Std.Usize.wrapping_add layout.token_start 1#usize) da hda)
        have hSub2 : wp.amount.val ≤ (fold32 unsigned signed verifier writePost lamportPost before l2 va.key).copied_lamports.val := by
          rw [hSt2V, ← hVLamEq]; exact hSub
        have hAdd2 : (fold32 unsigned signed verifier writePost lamportPost before l2 da.key).copied_lamports.val + wp.amount.val < 2 ^ 64 := by
          rw [hSt2D, ← hDLamEq]; exact hAdd
        obtain ⟨hDeb, _, _, hFrame⟩ :=
          lamport_step_effects lamportBoundary va da wp.amount
            (fold32 unsigned signed verifier writePost lamportPost before l2) hNe hSub2 hAdd2 htr
        have hFold3 : fold32 unsigned signed verifier writePost lamportPost before l3 =
            lamportPost va da wp.amount (fold32 unsigned signed verifier writePost lamportPost before l2) := by
          rw [hl3, fold32_append]; rfl
        refine ⟨fun i a hi ha => ?_, fun wp' hEq => ?_⟩
        · have hNeV : a.key ≠ va.key := unique i layout.token_start a va ha hva (by omega)
          have hNeD : a.key ≠ da.key :=
            unique i (Std.Usize.wrapping_add layout.token_start 1#usize) a da ha hda (by omega)
          rw [hFold3, hFrame a.key hNeV hNeD, hSt2]
        · have hWpEq : wp = wp' := by injection hEq with h1; injection h1
          subst hWpEq
          refine ⟨va, da, hva, hda, ?_, fun k hk1 hk2 => by rw [hFold3, hFrame k hk1 hk2]⟩
          rw [hFold3, hDeb, hSt2V]
  -- Stage 4: settle fee (SPL, Native, or none)
  have stable (i : Usize) (a : solana_account_info.AccountInfo)
      (hi : i.val < layout.token_start.val) (ha : Slice.index_usize accounts i = .ok a) :
      fold32 unsigned signed verifier writePost lamportPost before l4 a.key =
        fold unsigned signed verifier writePost before (pre.map Entry.pool) a.key := by
    cases hfp : feePlan with
    | none =>
      rw [hfp] at hf32
      rw [← hf32.2]
      exact hSettle3.1 i a hi ha
    | some ftp =>
      cases ftp with
      | Spl fp =>
        rw [hfp] at hf32 hprep
        have hn : inputs.has_fee = true := by
          by_contra hne
          have hz : inputs.has_fee = false := by simpa using hne
          have := AspisRefine.Pool.FeeV2.zero_fee_preparation (logged solana) program accounts inputs rent
            (runtime, []) (r1, pre) layout ready plan (some (.Spl fp)) created hz hprep
          cases this
        obtain ⟨master'', raw, hm'', hraw, hins, hvault, hdest⟩ :=
          AspisRefine.State.MarkerFold33.FeeV3.prepared_fee_plan_source eqRow (logged solana) program
            accounts inputs rent (runtime, []) (r1, pre) layout ready plan fp created hn hprep
        obtain ⟨l4_30, hf30, hl4⟩ := liftTrace30_inv _ l3 l4 _ hf32
        unfold feeTrace at hf30
        obtain ⟨post2, hfs, hl4_30⟩ := collect_inv _ Entry.pool [] l4_30 _ _ hf30
        simp only [List.nil_append] at hl4_30
        have feeFrame := AspisRefine.State.MarkerFold33.FeeV3.fee_settlement_prefix_frame eqRow metas clone
          execute boundary unsigned signed verifier writePost frame
          (fold32 unsigned signed verifier writePost lamportPost before l3) r2 after program accounts inputs
          master'' settlementMaster layout.token_start inputs.withdrawal rent fp raw hunique hs12 hraw hins
          hvault hdest post2 hfs
        rw [hl4, fold32_append, fold32_map_liftEntry30, hl4_30, feeFrame i a hi ha]
        exact hSettle3.1 i a hi ha
      | Native fp =>
        rw [hfp] at hf32 hPlanF
        obtain ⟨_, va, pa, hva, hpa, htr, hl4⟩ :=
          feeTrace32_native_inv solana r2 after accounts settlementMaster layout.token_start
            inputs.withdrawal fp l3 l4 hf32
        obtain ⟨_, _, va', pa', hva', hpa', hNe, hPLam, hAddP, hVaultB⟩ :=
          plan_fee_after_native_bounds eqRow program accounts master inputs.master inputs.request
            layout.token_start inputs.hints inputs.withdrawal inputs.has_fee is_native_p plan fp rent hPlanW hPlanF
        have hVaEq : va' = va := Result.ok_injective (hva'.symm.trans hva)
        have hPaEq : pa' = pa := Result.ok_injective (hpa'.symm.trans hpa)
        subst va'; subst pa'
        let pIdx := Std.Usize.wrapping_add layout.token_start (if inputs.withdrawal then 2#usize else 1#usize)
        have hPIdxVal : pIdx.val = layout.token_start.val + (if inputs.withdrawal then 2 else 1) := by
          dsimp only [pIdx]
          cases inputs.withdrawal
          · simpa using usize_wrapping_add_small_val layout.token_start 1#usize hs12 (by decide)
          · simpa using usize_wrapping_add_small_val layout.token_start 2#usize hs12 (by decide)
        have hPLamEq : fp.destination_before = (before pa.key).copied_lamports :=
          (lamportsCarried pIdx pa fp.destination_before hpa hPLam).trans (entryLamports pIdx pa hpa)
        have hSt3Bounds :
            fp.amount.val ≤ (fold32 unsigned signed verifier writePost lamportPost before l3 va.key).copied_lamports.val ∧
            (fold32 unsigned signed verifier writePost lamportPost before l3 pa.key).copied_lamports.val + fp.amount.val < 2 ^ 64 := by
          revert hVaultB; revert hs32; revert hPlanW; revert hSettle3
          cases plan with
          | none =>
            intro _ _ hs32' hVaultB
            obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts settlementMaster layout.token_start l2 l3 hs32'
            have hSt2V := hBeforeAt2 layout.token_start va (Nat.le_refl _) hva
            have hSt2P := hBeforeAt2 pIdx pa (by cases hW : inputs.withdrawal <;> rw [hW] at hPIdxVal <;> simp at hPIdxVal <;> omega) hpa
            have hVLamEq : fp.vault_before = (before va.key).copied_lamports :=
              (lamportsCarried layout.token_start va fp.vault_before hva hVaultB.1).trans (entryLamports layout.token_start va hva)
            rw [hl3, hSt2V, hSt2P, ← hVLamEq, ← hPLamEq]
            exact ⟨hVaultB.2, hAddP⟩
          | some twpv =>
            cases twpv with
            | Spl sp => intro _ _ _ hVaultB; exact False.elim hVaultB
            | Native wp =>
              intro hSettle3' hPlanW' _ hVaultB
              obtain ⟨vb, hVbLam, hSumLe⟩ := hVaultB
              obtain ⟨va2, da2, hva2, hda2, hDeb3, hFr3⟩ := hSettle3'.2 wp rfl
              have hVa2Eq : va2 = va := Result.ok_injective (hva2.symm.trans hva)
              subst va2
              have hVLamEq : vb = (before va.key).copied_lamports :=
                (lamportsCarried layout.token_start va vb hva hVbLam).trans (entryLamports layout.token_start va hva)
              -- Need `inputs.withdrawal = true` so `pIdx = token_start + 2 ≠ token_start + 1`!
              -- Wait: `inputs.withdrawal` is derived from `load_terminal_inputs_v1` matching `request.public = .Withdrawal _`!
              -- Since `plan = some (.Native wp)`, `request.public = .Withdrawal _`, so `inputs.withdrawal = true`!
              have hWithTrue : inputs.withdrawal = true :=
                load_terminal_withdrawal_of_native_plan program accounts data inputs master
                  layout.token_start is_native_p rent wp hload hPlanW'
              have hI1 : (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 :=
                usize_wrapping_add_small_val layout.token_start 1#usize hs12 (by decide)
              have hPNeV : pa.key ≠ va.key := hNe.symm
              have hPNeD : pa.key ≠ da2.key :=
                unique pIdx (Std.Usize.wrapping_add layout.token_start 1#usize) pa da2 hpa hda2
                  (by rw [hWithTrue] at hPIdxVal; simp at hPIdxVal; omega)
              have hSt3P : fold32 unsigned signed verifier writePost lamportPost before l3 pa.key = before pa.key :=
                (hFr3 pa.key hPNeV hPNeD).trans
                  (hBeforeAt2 pIdx pa (by rw [hWithTrue] at hPIdxVal; simp at hPIdxVal; omega) hpa)
              refine ⟨?_, ?_⟩
              · rw [← hVLamEq] at hDeb3; omega
              · rw [hSt3P, ← hPLamEq]; exact hAddP
        obtain ⟨_, _, _, hFrameF⟩ :=
          lamport_step_effects lamportBoundary va pa fp.amount
            (fold32 unsigned signed verifier writePost lamportPost before l3) hNe hSt3Bounds.1 hSt3Bounds.2 htr
        have hFold4 : fold32 unsigned signed verifier writePost lamportPost before l4 =
            lamportPost va pa fp.amount (fold32 unsigned signed verifier writePost lamportPost before l3) := by
          rw [hl4, fold32_append]; rfl
        have hNeV : a.key ≠ va.key := unique i layout.token_start a va ha hva (by omega)
        have hNeP : a.key ≠ pa.key :=
          unique i pIdx a pa ha hpa (by cases hW : inputs.withdrawal <;> rw [hW] at hPIdxVal <;> simp at hPIdxVal <;> omega)
        rw [hFold4, hFrameF a.key hNeV hNeP]
        exact hSettle3.1 i a hi ha
  -- Stage 5: terminalWrites
  have markerStable := stable layout.marker_index ma (by omega) hma
  have size3 : (fold32 unsigned signed verifier writePost lamportPost before l4 ma.key).copied_data.deref.val.length = 208 := by
    rw [markerStable]
    exact markerLength
  obtain ⟨outW30, hw30, hOutEq⟩ := liftTrace30_inv _ l4 out _ hw32
  obtain ⟨la, pa, ma', pi, pw, pe, le, ll, pl, ml, hla, hpa, hma', hpage, hle, hll, hpl, hml,
    fl, fp, fm, wl, wp, wm, hfold, writePrefix, writeLog, prefixFold⟩ :=
    terminalWrites_fold unsigned signed verifier writePost
      (fold32 unsigned signed verifier writePost lamportPost before l4)
      accounts layout inputs.lane verified image created [] outW30 hw30
  have em := Result.ok_injective (hma'.symm.trans hma)
  subst ma'
  obtain ⟨hpi, hpiMarker⟩ := terminal_page_index_source program accounts inputs.lane inputs.withdrawal
    inputs.has_fee is_native' inputs.hints layout hLayout la.key verified.authenticated.value.verified_afterstate
    pi pw pe hpage
  have stableLa : fold32 unsigned signed verifier writePost lamportPost before l4 la.key = before la.key :=
    (stable 2#usize la (by simp; omega) hla).trans (creationFrame la.key
      (unique 2#usize layout.payer_index la payer hla hpayer (by simp; omega))
      (unique 2#usize layout.marker_index la ma hla hma (by simp; omega)))
  have stablePa : fold32 unsigned signed verifier writePost lamportPost before l4 pa.key = before pa.key :=
    (stable pi pa (by omega) hpa).trans (creationFrame pa.key
      (unique pi layout.payer_index pa payer hpa hpayer (by omega))
      (unique pi layout.marker_index pa ma hpa hma (by omega)))
  have lenL : ll.val = (fold32 unsigned signed verifier writePost lamportPost before l4 la.key).copied_data.deref.val.length := by
    rw [stableLa]
    exact account_data_length_carried cellBytes carried before la (entryData 2#usize la hla) ll hll
  have lenP : pl.val = (fold32 unsigned signed verifier writePost lamportPost before l4 pa.key).copied_data.deref.val.length := by
    rw [stablePa]
    exact account_data_length_carried cellBytes carried before pa (entryData pi pa hpa) pl hpl
  have lenM : ml.val = (fold32 unsigned signed verifier writePost lamportPost before l4 ma.key).copied_data.deref.val.length := by
    cases hc : created with
    | none =>
      rw [hc] at hml
      rw [markerStable, (existing hc).1]
      exact account_data_length_carried cellBytes carried before ma (entryData layout.marker_index ma hma) ml hml
    | some n =>
      rw [hc] at hml
      have he := core.result.Result.Ok.inj (Result.ok_injective hml)
      rw [← he, size3]
      exact shortcut n hc
  obtain ⟨finalFields, prewriteFields⟩ := terminal_post_fields writePost writeBoundary
    (fold32 unsigned signed verifier writePost lamportPost before l4) la pa ma verified image pw le ll pl ml
    lenL lenP lenM fl fp fm wl wp wm
  have hOutLog : out = (l4 ++ writePrefix.map liftEntry30) ++
      [.WRITE ma 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) (.Ok ())] := by
    rw [hOutEq, writeLog, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rfl
  have hNil : fold unsigned signed verifier writePost
      (fold32 unsigned signed verifier writePost lamportPost before l4)
      ([] : List (Entry processor.SolanaPoolCpiRuntimeV1)) =
      fold32 unsigned signed verifier writePost lamportPost before l4 := rfl
  rw [hNil] at hfold prefixFold
  refine ⟨layout, ma, image, l4 ++ writePrefix.map liftEntry30, hma, hOutLog, ?_, ?_, ?_⟩
  · rw [fold32_append, fold32_map_liftEntry30, prefixFold, (prewriteFields ma.key).2]
    exact size3
  · rw [hOutEq, fold32_append, fold32_map_liftEntry30, hfold, (finalFields ma.key).2]
    exact size3
  · intro ownerRead
    rw [hOutEq, fold32_append, fold32_map_liftEntry30, hfold, (finalFields ma.key).1, markerStable]
    by_cases hc : created = none
    · rw [(existing hc).1, ownerRead, (existing hc).2]
    · exact createdOwner hc

/-- Carried-borrow + extended-log (`RuntimeFaithful32` + `transferLamportsPoolFnV2`)
version of `AspisMarkerFullFold33.root_marker_size`, covering BOTH SPL and Native-SOL terminal runs. -/
theorem root_marker_size_carried
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (root : Execution21)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lamportsCarried : ∀ i a lam, Slice.index_usize accounts i = .ok a →
      solana_account_info.AccountInfo.impl.lamports a = .ok lam → lam = cellLamports a.lamports)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (entryLamports : AspisContracts.EntryLamports cellLamports accounts root)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (createVisible : TerminalCreationCopyVisible createExecute unsigned signed verifier writePost
      root.pre program accounts data rent runtime)
    (out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : run32 solana program accounts data slot rent runtime [] = .ok ((.Ok (), after), out))
    (faithful : AspisContracts.RuntimeFaithful32 solana program accounts data slot rent runtime
      unsigned signed verifier writePost lamportPost root)
    (success : root.RootSuccess) :
    ∃ (layout : pair_forest.PairForestSpendLayoutV1) (account : solana_account_info.AccountInfo)
      (markerImage : Array U8 208#usize) (priorLog : List (Entry32 processor.SolanaPoolCpiRuntimeV1)),
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      out = priorLog ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImage) (.Ok ())] ∧
      (fold32 unsigned signed verifier writePost lamportPost root.pre priorLog account.key).copied_data.deref.val.length = 208 ∧
      (root.post account.key).copied_data.deref.val.length = 208 ∧
      (root.post account.key).copied_data.deref.val.length ≠ 209 ∧
      ((root.pre account.key).copied_owner = account.owner →
        (root.post account.key).copied_owner = program ∧
        (root.post account.key).copied_data.deref.val.length = 208) := by
  obtain ⟨layout, account, image, priorLog, hi, hl, hpre, hlen, howner⟩ := full_fold_marker_carried
    eqRow clone metas createExecute createBoundary unsigned signed
    createMeta allocateMeta assignMeta transferMeta
    unsignedFrame signedFrame createFrame (verifierInvocation VerifierAccepts response) verifier
    verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
    lamportPost lamportBoundary root.pre
    cellBytes carried cellLamports program accounts lamportsCarried entryData entryLamports
    data slot rent runtime after createVisible out h
  have endpoint := faithful success after out h
  change root.post = fold32 unsigned signed verifier writePost lamportPost root.pre out at endpoint
  have postLen : (root.post account.key).copied_data.deref.val.length = 208 := by
    rw [endpoint]
    exact hlen
  refine ⟨layout, account, image, priorLog, hi, hl, hpre, postLen, ?_, ?_⟩
  · omega
  · intro entryOwner
    refine ⟨?_, postLen⟩
    rw [endpoint]
    exact howner entryOwner

#print axioms account_data_length_carried
#print axioms populated_account_carried
#print axioms classifier_excludes_occupied_carried
#print axioms fresh_plan_excludes_occupied_carried
#print axioms TerminalCreationCopyVisible.of_copyOneState
#print axioms seed_log_copy_at
#print axioms created_marker_log_fields_carried
#print axioms marker_log_fields_carried
#print axioms full_fold_marker_carried
#print axioms root_marker_size_carried

end AspisSequenceInvariants.CarriedBorrow
end
