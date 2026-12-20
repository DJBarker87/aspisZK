import E2EHarvestRecordedExact
import E2EAdopted20261213

/-!
# E2EHarvestProposedRuntimeRows — Reduction of F1 runtime premises to minimal proposed Solana runtime rows

This module separates Aspis Pool and verifier source-level proofs (which are proved from the
translated `AspisX1` and `AspisX2` code) from the four remaining Solana / Agave runtime boundary
statements in `AspisE2E.PortH.G3.rich_funds_recorded`:

1. `PreprocessFeePayerOwnerRow` (reduces `balanceFootprint`): Agave transaction preprocessing
   (`before → entry`) only changes lamports on accounts owned by `system_program::id()`.
   Proved discharge: `balanceFootprint_of_preprocessFeePayerOwnerRow` removes Aspis `natives`
   from the runtime row.
2. `SignedCopyCpiReadbackRow32` (reduces `TerminalCreationCopyVisible`): when a signed CPI
   returns an `AccountCopyV1` via `invoke_signed_copy_v1`, Agave's CPI write-back into the
   caller's `AccountInfo` slice matches the post-CPI physical state at that key.
   Proved discharge: `terminalCreationCopyVisible_of_signedCopyCpiReadbackRow32` proves
   `TerminalCreationCopyVisible` from translated Aspis Pool code (`load_terminal_inputs_magic`,
   `processTraceAt7S_terminal_of_magic`, `terminalTrace32_stagesS`, `liftTrace30_inv`), removing
   all references to `pair_forest.load_terminal_inputs_v1` and `prepare_terminal_marker_v1` from
   the runtime row.
3. `CpiReturnDataAttributionRow` (reduces `attr` / `ReplyCell`, C7): a successful verifier CPI
   executes the deployed verifier entrypoint and `sol_get_return_data` returns the bytes emitted
   by its `sol_set_return_data` trace.
   Proved discharge: `replyCell_of_cpiReturnDataAttributionRow` proves `ReplyCell` from
   translated Aspis verifier code (`payment_successful_wrapper_setter`, `payment_return_shape`),
   removing `wrapperSetterReport`, `PaymentMagic`, `prior`, and `observeWrites` from the runtime
   row.
4. `AgaveExecutesPoolEntrypointRow` (isolates `hProc`, C1; `RootSuccess` is proved separately by
   construction in `E2EHarvestCampaignTrace`): a committed top-level instruction targeting `pool`
   executes the deployed SBF program translated as `processAt7 env pool infos ix.data.slice`.

**STATUS: ALL FOUR ROWS ADOPTED BY THE OWNER (13 Dec 2026). Rows 1-2 are Solana runtime rows. Rows 3-4 (CpiReturnDataAttributionRow, AgaveExecutesPoolEntrypointRow) are the TRUSTED TOOLCHAIN BOUNDARY: they assume the deployed SBF binaries behave as their Rust sources translated by Charon/Aeneas and that Agave executes them faithfully. They are not runtime facts.**
Every row is stated as a named `Prop` (never a Lean `axiom`) with Agave source references and
proved satisfiability and refutability witnesses.

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.ProposedRuntime

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.NativeSol
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.State.Fold8
open AspisX2.PortS
open AspisE2E.AsmGlue.Custody
open AspisE2E.PortH AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3
open AspisE2E.PortH.RuntimeNP AspisE2E.OracleRow
open AspisE2E.CheckpointRoots.PortS (ZRowS)
open AspisE2E.FaithfulVaultEffect (ClusterRentMinAt)
open AspisE2E.PoolPoseidonBridge (load_terminal_inputs_magic)
open AspisRefine.Pool.Combined32.PortS (terminalTrace32_stagesS)

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
attribute [local instance] Classical.propDecidable

/-! ## 1. Proposed Row 1: `PreprocessFeePayerOwnerRow` (reduces `balanceFootprint`) -/

/-- **ADOPTED BY OWNER 13 Dec 2026**: Agave fee-payer preprocessing row.

Source reference:
- Agave `svm/src/transaction_processor.rs` (`validate_transaction_nonce_and_fee_payer`)
- Agave `svm/src/account_loader.rs` (`validate_fee_payer`, checking
  `system_program::check_id(fee_payer_account.owner())` before deducting fees from the fee payer's
  lamports; no other account's lamports are modified during transaction preprocessing).

Covers: transaction preprocessing (`before → entry`) only modifies `copied_lamports` on accounts
owned by `system_program::id()`.
Does not cover: fee amounts, durable nonce values, Pool instruction execution (`entry → after`),
or Aspis vault invariants. -/
def PreprocessFeePayerOwnerRow (system : solana_pubkey.Pubkey) (t : Transaction21) : Prop :=
  ∀ key, (t.entry key).copied_lamports ≠ (t.before key).copied_lamports →
    (t.before key).copied_owner = system

/-- Proved discharge: `PreprocessFeePayerOwnerRow` implies `balanceFootprint` for every tracked
native vault in `natives` without mentioning Aspis vaults inside the runtime row. -/
theorem balanceFootprint_of_preprocessFeePayerOwnerRow
    {system : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    (hRow : PreprocessFeePayerOwnerRow system t.1) :
    ∀ nv : NativeVaultSpec, balanceFootprint system nv.vaultKey t :=
  fun nv => hRow nv.vaultKey

/-- Proved satisfiability witness: a committed transaction whose preprocessing debits a
System-owned fee payer while leaving a Pool-owned vault untouched satisfies
`PreprocessFeePayerOwnerRow`, with `entry ≠ before`. -/
theorem preprocessFeePayerOwnerRow_sat
    (system pool payer vault : solana_pubkey.Pubkey) (hNe : payer ≠ vault) :
    ∃ t : Transaction21,
      PreprocessFeePayerOwnerRow system t ∧
      (t.entry payer).copied_lamports ≠ (t.before payer).copied_lamports ∧
      (t.entry vault).copied_lamports = (t.before vault).copied_lamports := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let sBefore : PhysicalAccountState := fun k =>
    if k = payer then { copied_owner := system, copied_lamports := 10000#u64, copied_data := emptyVec }
    else { copied_owner := pool, copied_lamports := 5000000#u64, copied_data := emptyVec }
  let sEntry : PhysicalAccountState := fun k =>
    if k = payer then { copied_owner := system, copied_lamports := 5000#u64, copied_data := emptyVec }
    else sBefore k
  refine ⟨⟨[], sBefore, sEntry, sEntry, sBefore, true⟩, ?_, ?_, ?_⟩
  · intro k hChg
    by_cases hp : k = payer
    · subst hp; simp [sBefore]
    · exact False.elim (hChg (by simp [sEntry, hp]))
  · intro hEq
    have hv := congrArg UScalar.val hEq
    simp [sEntry, sBefore] at hv
  · simp [sEntry, hNe.symm]

/-- Non-triviality witness: modifying a non-System-owned account's lamports during preprocessing
violates `PreprocessFeePayerOwnerRow`. -/
theorem preprocessFeePayerOwnerRow_refutable
    (system pool vault : solana_pubkey.Pubkey) (hNe : pool ≠ system) :
    ∃ t : Transaction21, ¬ PreprocessFeePayerOwnerRow system t := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let sBefore : PhysicalAccountState := fun _ =>
    { copied_owner := pool, copied_lamports := 5000000#u64, copied_data := emptyVec }
  let sEntry : PhysicalAccountState := fun _ =>
    { copied_owner := pool, copied_lamports := 4000000#u64, copied_data := emptyVec }
  refine ⟨⟨[], sBefore, sEntry, sEntry, sBefore, true⟩, ?_⟩
  intro hRow
  have hOwn := hRow vault (by
    intro hEq
    have hv := congrArg UScalar.val hEq
    simp [sEntry, sBefore] at hv)
  exact hNe hOwn

/-! ## 2. Proposed Row 2: `SignedCopyCpiReadbackRow32` (reduces `TerminalCreationCopyVisible`) -/

/-- **ADOPTED BY OWNER 13 Dec 2026**: Agave signed-CPI account readback row.

Source reference:
- Agave `program-runtime/src/invoke_context.rs` (`update_caller_account` / `process_instruction`:
  when a CPI returns `Ok(())`, Agave copies the callee's mutated owner, lamports, and data back
  into the caller's `AccountInfo` slice before returning control to the caller).
- Aspis Pool CPI read wrapper: `programs/aspis-pool/src/account_write.rs:146-165`
  (`invoke_signed_copy_v1` invokes `solana_program::program::invoke_signed` and immediately copies
  `copied_owner`, `copied_lamports`, and `copied_data` from `account_infos[index]`).

Covers: along a root's combined CPI/write/transfer log `log` starting from `st`, whenever an
`invoke_signed_copy_v1` entry returns `Ok copy` matching `execute`, the post-CPI physical state
`s ix infos seeds curSt account.key` equals `copy`.
Does not cover: Aspis marker-creation logic (`load_terminal_inputs_v1`,
`prepare_terminal_marker_v1`), account-frame preservation of non-writable accounts (already
adopted as `copyOneFrame` / `CopyOwnerAndAccountFrame`), or System-program semantics. -/
def SignedCopyCpiReadbackRow32 {R : Type}
    (execute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) :
    PhysicalAccountState → List (Entry32 R) → Prop
  | _, [] => True
  | st, e :: rest =>
      (match e with
       | .pool (.invoke_signed_copy_v1 _ _ ix infos seeds index (.Ok copy)) =>
           execute ix infos seeds index = .ok (.Ok copy) →
           ∀ account, Slice.index_usize infos index = .ok account →
             s ix infos seeds st account.key = copy
       | _ => True) ∧
      SignedCopyCpiReadbackRow32 execute u s v w lp (effect32 u s v w lp st e) rest

private theorem signedCopyCpiReadbackRow32_append {R : Type}
    (execute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (st : PhysicalAccountState) (l1 l2 : List (Entry32 R))
    (h : SignedCopyCpiReadbackRow32 execute u s v w lp st (l1 ++ l2)) :
    SignedCopyCpiReadbackRow32 execute u s v w lp st l1 ∧
    SignedCopyCpiReadbackRow32 execute u s v w lp (fold32 u s v w lp st l1) l2 := by
  induction l1 generalizing st with
  | nil => exact ⟨trivial, h⟩
  | cons e rest ih =>
    obtain ⟨he, hrest⟩ := h
    obtain ⟨h1, h2⟩ := ih (effect32 u s v w lp st e) hrest
    exact ⟨⟨he, h1⟩, h2⟩

private theorem settleTrace32_prefix {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (lIn lOut : List (Entry32 R)) (res : core.result.Result Unit solana_program_error.ProgramError × R)
    (h : settleTrace32 inst r accounts master start plan lIn = .ok (res, lOut)) :
    ∃ tail, lOut = lIn ++ tail := by
  unfold settleTrace32 at h
  cases plan with
  | none =>
    dsimp only [MonadLift.monadLift, liftM, MonadLiftT.monadLift, StateT.lift] at h
    obtain ⟨_, _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    exact ⟨[], (Prod.mk.inj (Result.ok_injective hEq)).2.symm.trans (List.append_nil _).symm⟩
  | some p =>
    cases p with
    | Spl sp =>
      obtain ⟨log30, _, eq⟩ := liftTrace30_inv _ _ _ _ h
      exact ⟨log30.map liftEntry30, eq⟩
    | Native np =>
      dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
        StateT.bind, StateT.lift, StateT.pure, transferLamports32, emit32] at h
      obtain ⟨⟨ai, lA⟩, hA, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨_, _, hEqA⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hA
      have hlA : lA = lIn := (Prod.mk.inj (Result.ok_injective hEqA)).2.symm
      subst lA
      obtain ⟨⟨i, lB⟩, hB, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨_, _, hEqB⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hB
      have hlB : lB = lIn := (Prod.mk.inj (Result.ok_injective hEqB)).2.symm
      subst lB
      obtain ⟨⟨ai1, lC⟩, hC, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨_, _, hEqC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
      have hlC : lC = lIn := (Prod.mk.inj (Result.ok_injective hEqC)).2.symm
      subst lC
      obtain ⟨⟨r0, lD⟩, hD, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨r0', _, hEqD⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hD
      have hlD : lD = lIn ++ [.TRANSFER_LAMPORTS ai ai1 np.amount r0'] :=
        (Prod.mk.inj (Result.ok_injective hEqD)).2.symm
      subst lD
      obtain ⟨_, _, hEqOut⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      have hlOut : lOut = lIn ++ [.TRANSFER_LAMPORTS ai ai1 np.amount r0'] :=
        (Prod.mk.inj (Result.ok_injective hEqOut)).2.symm
      exact ⟨[.TRANSFER_LAMPORTS ai ai1 np.amount r0'], hlOut⟩

private theorem feeTrace32_prefix {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (r : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool) (plan : pair_forest.TerminalWithdrawalPlanV1)
    (lIn lOut : List (Entry32 R)) (res : core.result.Result Unit solana_program_error.ProgramError × R)
    (h : feeTrace32 inst r accounts master start withdrawal plan lIn = .ok (res, lOut)) :
    ∃ tail, lOut = lIn ++ tail := by
  unfold feeTrace32 at h
  cases plan with
  | Spl sp =>
    obtain ⟨log30, _, eq⟩ := liftTrace30_inv _ _ _ _ h
    exact ⟨log30.map liftEntry30, eq⟩
  | Native np =>
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
      StateT.bind, StateT.lift, StateT.pure, transferLamports32, emit32] at h
    obtain ⟨⟨ai, lA⟩, hA, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨_, _, hEqA⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hA
    have hlA : lA = lIn := (Prod.mk.inj (Result.ok_injective hEqA)).2.symm
    subst lA
    cases withdrawal with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i0, lB⟩, hB, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨_, _, hEqB⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hB
      have hlB : lB = lIn := (Prod.mk.inj (Result.ok_injective hEqB)).2.symm
      subst lB
      obtain ⟨⟨ai1, lC⟩, hC, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨_, _, hEqC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
      have hlC : lC = lIn := (Prod.mk.inj (Result.ok_injective hEqC)).2.symm
      subst lC
      obtain ⟨⟨r0, lD⟩, hD, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨r0', _, hEqD⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hD
      have hlD : lD = lIn ++ [.TRANSFER_LAMPORTS ai ai1 np.amount r0'] :=
        (Prod.mk.inj (Result.ok_injective hEqD)).2.symm
      subst lD
      obtain ⟨_, _, hEqOut⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      have hlOut : lOut = lIn ++ [.TRANSFER_LAMPORTS ai ai1 np.amount r0'] :=
        (Prod.mk.inj (Result.ok_injective hEqOut)).2.symm
      exact ⟨[.TRANSFER_LAMPORTS ai ai1 np.amount r0'], hlOut⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨i0, lB⟩, hB, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨_, _, hEqB⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hB
      have hlB : lB = lIn := (Prod.mk.inj (Result.ok_injective hEqB)).2.symm
      subst lB
      obtain ⟨⟨ai1, lC⟩, hC, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨_, _, hEqC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
      have hlC : lC = lIn := (Prod.mk.inj (Result.ok_injective hEqC)).2.symm
      subst lC
      obtain ⟨⟨r0, lD⟩, hD, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨r0', _, hEqD⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hD
      have hlD : lD = lIn ++ [.TRANSFER_LAMPORTS ai ai1 np.amount r0'] :=
        (Prod.mk.inj (Result.ok_injective hEqD)).2.symm
      subst lD
      obtain ⟨_, _, hEqOut⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      have hlOut : lOut = lIn ++ [.TRANSFER_LAMPORTS ai ai1 np.amount r0'] :=
        (Prod.mk.inj (Result.ok_injective hEqOut)).2.symm
      exact ⟨[.TRANSFER_LAMPORTS ai ai1 np.amount r0'], hlOut⟩

/-- **Proved Aspis Pool theorem (NOT proposed)**: for any successful Pool root log
`processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log)`,
the pure Solana CPI readback row `SignedCopyCpiReadbackRow32` on `log` discharges
`TerminalCreationCopyVisible`. All Aspis `pair_forest` dispatch and preparation structure is
proved directly from the translated `AspisX2` code. -/
theorem terminalCreationCopyVisible_of_signedCopyCpiReadbackRow32
    {env : InvocationSyscalls7} {pool : solana_pubkey.Pubkey}
    {accounts : Slice solana_account_info.AccountInfo} {data : Slice U8}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState}
    {before : PhysicalAccountState}
    {log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)}
    (hTrace : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log))
    (hRow : SignedCopyCpiReadbackRow32 createExecute u s v w lp before log) :
    ∀ rent, env.rent = .ok (.Ok rent) →
      AspisSequenceInvariants.CarriedBorrow.TerminalCreationCopyVisible
        createExecute u s v w before pool accounts data rent () := by
  intro rent hRent inputs layout ready plan feePlan n r1 pre initCalls rIn rOut ix infos seeds index copy account
    hLoad hPrep hPreEq hExec hIdx
  have hMagic : data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8] :=
    load_terminal_inputs_magic hLoad
  obtain ⟨clock, rent', _, hRent', hTerm⟩ :=
    processTraceAt7S_terminal_of_magic env pool accounts data log hTrace hMagic
  have hRentEq : rent' = rent :=
    core.result.Result.Ok.inj (Result.ok_injective (hRent'.symm.trans hRent))
  subst rent'
  obtain ⟨inputs', layout', ready', plan', feePlan', created', r1', r2', verified', host1',
    master', image', l1, l2, l3, l4, hLoad', hPrep32, hVer32, _, hSet32, hFee32, _, hW32⟩ :=
    terminalTrace32_stagesS solana pool accounts data clock.slot rent () () () () [] log hTerm
  have hInputsEq : inputs' = inputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
  subst inputs'
  -- `l1` is `pre.map Entry32.pool`
  obtain ⟨log30, hPrep30, hL1Eq⟩ := liftTrace30_inv _ _ _ _ hPrep32
  unfold prepareTrace collect at hPrep30
  obtain ⟨⟨resP, rtP, callsP⟩, hCallP, hOkP⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hPrep30
  have hPrepSame := Result.ok_injective (hCallP.symm.trans hPrep)
  have hCallsEq : callsP = pre := (Prod.mk.inj (Prod.mk.inj hPrepSame).2).2
  subst callsP
  have hLog30Eq : log30 = pre.map Entry.pool := (Prod.mk.inj (Result.ok_injective hOkP)).2.symm
  subst log30
  have hL1Pool : l1 = pre.map Entry32.pool := by
    rw [hL1Eq, List.nil_append, List.map_map]
    rfl
  -- Show `l1` is a prefix of `log` across verify, settle, fee, and writes
  obtain ⟨vLog, _, hL2Eq⟩ := liftTrace30_inv _ _ _ _ hVer32
  obtain ⟨sTail, hL3Eq⟩ := settleTrace32_prefix _ _ _ _ _ _ _ _ _ hSet32
  have hL4Pre : ∃ fTail, l4 = l3 ++ fTail := by
    cases feePlan' with
    | none => exact ⟨[], hFee32.2.symm.trans (List.append_nil _).symm⟩
    | some fp => exact feeTrace32_prefix _ _ _ _ _ _ _ _ _ _ hFee32
  obtain ⟨fTail, hL4Eq⟩ := hL4Pre
  obtain ⟨wLog, _, hOutEq⟩ := liftTrace30_inv _ _ _ _ hW32
  have hLogSplit : ∃ tail, log = pre.map Entry32.pool ++ tail := by
    refine ⟨vLog.map liftEntry30 ++ sTail ++ fTail ++ wLog.map liftEntry30, ?_⟩
    rw [hOutEq, hL4Eq, hL3Eq, hL2Eq, hL1Pool]
    simp only [List.append_assoc]
  obtain ⟨tail, hLogEq⟩ := hLogSplit
  rw [hLogEq, hPreEq, List.map_append, List.map_cons, List.map_nil, List.append_assoc] at hRow
  have hAtCopy := (signedCopyCpiReadbackRow32_append createExecute u s v w lp before
    (initCalls.map Entry32.pool)
    ([Entry32.pool (.invoke_signed_copy_v1 rIn rOut ix infos seeds index (.Ok copy))] ++ tail)
    hRow).2
  have hStep := hAtCopy.1 hExec account hIdx
  have hFoldEq : fold32 u s v w lp before (initCalls.map Entry32.pool) =
      fold u s v w before (initCalls.map Entry.pool) := by
    have hMap : initCalls.map Entry32.pool = (initCalls.map Entry.pool).map liftEntry30 := by
      rw [List.map_map]; rfl
    rw [hMap]
    exact fold32_map_liftEntry30 u s v w lp before (initCalls.map Entry.pool)
  rw [hFoldEq] at hStep
  exact hStep

/-- Proved satisfiability witness for `SignedCopyCpiReadbackRow32`: given any per-key post-CPI
update rule `copyFn`, defining `execute` to return `copyFn` at `infos[index].key` and defining
`s` to update every key via `copyFn` satisfies `SignedCopyCpiReadbackRow32` for every initial
state `st` and log `L`. -/
theorem signedCopyCpiReadbackRow32_sat {R : Type}
    (u v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (copyFn : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      Slice (Slice (Slice U8)) → solana_pubkey.Pubkey → account_write.AccountCopyV1) :
    ∃ (execute : SignedCopyOneSemantics) (s : SignedInvocationPostState),
      (∀ ix infos seeds idx acc, Slice.index_usize infos idx = .ok acc →
        execute ix infos seeds idx = .ok (.Ok (copyFn ix infos seeds acc.key))) ∧
      ∀ (st : PhysicalAccountState) (L : List (Entry32 R)),
        SignedCopyCpiReadbackRow32 execute u s v w lp st L := by
  let execute : SignedCopyOneSemantics := fun ix infos seeds idx =>
    match (Slice.index_usize infos idx).match with
    | .ok acc => .ok (.Ok (copyFn ix infos seeds acc.key))
    | _ => .ok (.Err .InvalidAccountData)
  let s : SignedInvocationPostState := fun ix infos seeds _ k => copyFn ix infos seeds k
  refine ⟨execute, s, ?_, ?_⟩
  · intro ix infos seeds idx acc hIdx
    simp only [execute, hIdx, Result.match.ok]
  · intro st L
    induction L generalizing st with
    | nil => trivial
    | cons e rest ih =>
      refine ⟨?_, ih (effect32 u s v w lp st e)⟩
      cases e with
      | pool c =>
        cases c with
        | invoke_signed_copy_v1 _ _ ix infos seeds idx res =>
          cases res with
          | Err _ => trivial
          | Ok copy =>
            intro hExec account hIdx
            simp only [execute, hIdx, Result.match.ok] at hExec
            exact (core.result.Result.Ok.inj (Result.ok_injective hExec))
        | _ => trivial
      | verifier _ => trivial
      | WRITE _ _ _ _ _ => trivial
      | TRANSFER_LAMPORTS _ _ _ _ => trivial

/-- Non-triviality witness: if `s` leaves lamports at `0` while `execute` returns a copy with
lamports `1`, `SignedCopyCpiReadbackRow32` is violated. -/
theorem signedCopyCpiReadbackRow32_refutable {R : Type} (r0 : R)
    (u v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (ix : solana_instruction.Instruction) (acc : solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (owner : solana_pubkey.Pubkey) :
    ∃ (execute : SignedCopyOneSemantics) (s : SignedInvocationPostState)
      (st : PhysicalAccountState) (L : List (Entry32 R)),
      ¬ SignedCopyCpiReadbackRow32 execute u s v w lp st L := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let copy0 : account_write.AccountCopyV1 :=
    { copied_owner := owner, copied_lamports := 0#u64, copied_data := emptyVec }
  let copy1 : account_write.AccountCopyV1 :=
    { copied_owner := owner, copied_lamports := 1#u64, copied_data := emptyVec }
  let infos : Slice solana_account_info.AccountInfo := Slice.from [acc] (by scalar_tac)
  let execute : SignedCopyOneSemantics := fun _ _ _ _ => .ok (.Ok copy1)
  let s : SignedInvocationPostState := fun _ _ _ _ _ => copy0
  let st : PhysicalAccountState := fun _ => copy0
  let L : List (Entry32 R) :=
    [.pool (.invoke_signed_copy_v1 r0 r0 ix infos seeds 0#usize (.Ok copy1))]
  refine ⟨execute, s, st, L, ?_⟩
  intro hRow
  have hIdx : Slice.index_usize infos 0#usize = .ok acc := by
    simp [infos, Slice.index_usize, Slice.from_val]
  have hEq := hRow.1 rfl acc hIdx
  have hLam := congrArg (fun c => c.copied_lamports.val) hEq
  simp [s, copy0, copy1] at hLam

/-! ## 3. Proposed Row 3: `CpiReturnDataAttributionRow` (reduces `attr` / `ReplyCell`, C7) -/

/-- Parametric form of `CpiReturnDataAttributionRow` over arbitrary callee entrypoint and
return-data trace interpretations (used for satisfiability and refutability witnesses). -/
def CpiReturnDataAttributionRowFor
    (entryFn : solana_pubkey.Pubkey → Slice AspisX1.solana_account_info.AccountInfo → Slice U8 →
      Result (core.result.Result Unit AspisX1.solana_program_error.ProgramError))
    (traceFn : solana_pubkey.Pubkey → Slice AspisX1.solana_account_info.AccountInfo → Slice U8 →
      Result (core.result.Result ReturnWrites AspisX1.solana_program_error.ProgramError))
    (dc : DataCells) (lc : LamportCells)
    (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (ret : AspisX2.InvocationReturnData) : Prop :=
  entryFn ix.program_id (paymentCpiEntry dc lc infos) ix.data.slice = .ok (.Ok ()) ∧
  ∀ bytes : alloc.vec.Vec U8,
    traceFn ix.program_id (paymentCpiEntry dc lc infos) ix.data.slice =
      .ok (.Ok [(ix.program_id, bytes)]) →
    ∃ returned : alloc.vec.Vec U8,
      returned.slice.val = bytes.slice.val ∧ ret = some (ix.program_id, returned)

/-- **ADOPTED BY OWNER 13 Dec 2026**: Agave CPI execution and return-data
attribution row for a verifier CPI.

Source reference:
- Agave `program-runtime/src/invoke_context.rs` (`process_instruction` CPI dispatch and
  `transaction_context.set_return_data` / `get_return_data`).
- Agave `programs/bpf_loader/src/syscalls/mod.rs` (`SyscallSetReturnData`, `SyscallGetReturnData`).
- Aspis Pool CPI return-data wrapper: `programs/aspis-pool/src/account_write.rs:228-235`
  (`invoke_for_return_data_v1` clears return data, invokes the callee via `program::invoke`, and
  reads back `program::get_return_data()`).

Covers: a successful verifier CPI (`invoke_for_return_data_v1 ix infos = .ok (.Ok ret)`) executes
the deployed verifier program translated as `process_r1_cost_probe_instruction`, and Agave's
`sol_get_return_data` returns the `(program_id, bytes)` buffer emitted by the callee's
`sol_set_return_data` trace.
Does not cover: Aspis verifier parsing, STARK verification, `PaymentMagic` routing, or
`wrapperSetterReport` semantics (all proved from `AspisX1`). -/
def CpiReturnDataAttributionRow (dc : DataCells) (lc : LamportCells)
    (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (ret : AspisX2.InvocationReturnData) : Prop :=
  CpiReturnDataAttributionRowFor
    AspisX1.process_r1_cost_probe_instruction
    AspisRefine.Payment.sourceReturnTrace
    dc lc ix infos ret

/-- **Proved Aspis verifier theorem (NOT proposed)**: from `CpiReturnDataAttributionRow` alone,
derive `ReplyCell` using `payment_successful_wrapper_setter` (`E2EPortHG1MorningReturnWrapper`)
and `payment_return_shape` (`AspisPaymentReturnCell`). -/
theorem replyCell_of_cpiReturnDataAttributionRow
    {dc : DataCells} {lc : LamportCells}
    {ix : AspisX2.solana_instruction.Instruction}
    {infos : Slice AspisX2.solana_account_info.AccountInfo}
    {ret : AspisX2.InvocationReturnData}
    (hRow : CpiReturnDataAttributionRow dc lc ix infos ret) :
    ReplyCell dc lc ix infos ret := by
  intro magic
  obtain ⟨hRun, hRet⟩ := hRow
  obtain ⟨bytes, _, _, hReport, hTrace⟩ :=
    payment_successful_wrapper_setter ix.program_id (paymentCpiEntry dc lc infos)
      ix.data.slice magic hRun
  rw [hReport]
  refine ⟨rfl, ?_⟩
  intro b hb
  cases hb
  obtain ⟨returned, hSliceEq, hRetEq⟩ := hRet (alloc.slice.Slice.into_vec bytes.to_slice) hTrace
  have hBytesEq : returned.slice.val = bytes.val := by
    rw [hSliceEq]
    simp [alloc.slice.Slice.into_vec, Array.to_slice, Slice.val, Slice.from,
      Data.ListN.ListN.from_to_inverse]
  refine ⟨[], returned, hBytesEq, ?_⟩
  rw [hRetEq]
  exact (payment_return_shape [] ix.program_id bytes returned hBytesEq).1

/-- Proved parametric satisfiability witness for `CpiReturnDataAttributionRowFor`: under the
standard Agave callee execution and return-data readback model, the row holds with a non-empty
792-byte return buffer. -/
theorem cpiReturnDataAttributionRowFor_sat
    (dc : DataCells) (lc : LamportCells)
    (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (buf : alloc.vec.Vec U8) :
    ∃ entryFn traceFn ret,
      CpiReturnDataAttributionRowFor entryFn traceFn dc lc ix infos ret ∧
      ret = some (ix.program_id, buf) := by
  refine ⟨fun _ _ _ => .ok (.Ok ()),
    fun pid _ _ => .ok (.Ok [(pid, buf)]),
    some (ix.program_id, buf), ?_, rfl⟩
  refine ⟨rfl, ?_⟩
  intro bytes hEq
  have hPair := List.cons.inj (core.result.Result.Ok.inj (Result.ok_injective hEq))
  have hB : bytes = buf := (Prod.mk.inj hPair.1).2.symm
  subst hB
  exact ⟨bytes, rfl, rfl⟩

/-- Non-triviality witness: returning `none` when the callee emitted a buffer violates
`CpiReturnDataAttributionRowFor`. -/
theorem cpiReturnDataAttributionRowFor_refutable
    (dc : DataCells) (lc : LamportCells)
    (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (buf : alloc.vec.Vec U8) :
    ∃ entryFn traceFn ret,
      ¬ CpiReturnDataAttributionRowFor entryFn traceFn dc lc ix infos ret := by
  refine ⟨fun _ _ _ => .ok (.Ok ()),
    fun pid _ _ => .ok (.Ok [(pid, buf)]),
    none, ?_⟩
  rintro ⟨_, hRet⟩
  obtain ⟨_, _, hNone⟩ := hRet buf rfl
  cases hNone

/-! ## 4. Proposed Row 4: `AgaveExecutesPoolEntrypointRow` (isolates `hProc`, C1) -/

/-- Parametric form of `AgaveExecutesPoolEntrypointRow` over an arbitrary Pool entrypoint
interpretation (used for satisfiability and refutability witnesses). -/
def AgaveExecutesPoolEntrypointRowFor
    (procFn : InvocationSyscalls7 → solana_pubkey.Pubkey →
      Slice solana_account_info.AccountInfo → Slice U8 →
      Result (core.result.Result Unit solana_program_error.ProgramError))
    (pool : solana_pubkey.Pubkey) (env : InvocationSyscalls7) (r : Execution21) : Prop :=
  ∀ ix infos sg b a ok body,
    r = .call ix infos sg b a ok body →
    ix.program_id = pool →
    ok = true →
    procFn env pool infos ix.data.slice = .ok (.Ok ())

/-- **ADOPTED BY OWNER 13 Dec 2026**: Agave SBF execution row for the deployed Aspis
Pool program.

Source reference:
- Agave `program-runtime/src/invoke_context.rs` (`process_instruction` / `invoke_builtin_function`)
  and `programs/bpf_loader/src/lib.rs` (`execute`): a Solana transaction commits only if every
  top-level instruction's program entrypoint returns `Ok(())`; for a top-level instruction whose
  `program_id` is `pool`, Agave executes the deployed SBF bytecode compiled from
  `programs/aspis-pool/src/processor.rs::process_instruction` with the invocation's syscall
  environment `env` (`stack_height = 1`, `Clock`, `Rent`).

Covers: a committed top-level Pool instruction (`ix.program_id = pool`, `ok = true`) implies
`processAt7 env pool infos ix.data.slice = .ok (.Ok ())` for the invocation's `env`.
Does not cover: SBF/LLVM compiler refinement (D5), CPI return-data attribution (covered by
`CpiReturnDataAttributionRow`), non-Pool instructions (`ix.program_id ≠ pool`), or any internal
Aspis Pool instruction logic (proved from `AspisX2`). -/
def AgaveExecutesPoolEntrypointRow (pool : solana_pubkey.Pubkey)
    (env : InvocationSyscalls7) (r : Execution21) : Prop :=
  AgaveExecutesPoolEntrypointRowFor processAt7 pool env r

/-- Proved parametric satisfiability witness for `AgaveExecutesPoolEntrypointRowFor`. -/
theorem agaveExecutesPoolEntrypointRowFor_sat
    (pool : solana_pubkey.Pubkey) (env : InvocationSyscalls7) :
    ∃ procFn, ∀ r : Execution21, AgaveExecutesPoolEntrypointRowFor procFn pool env r :=
  ⟨fun _ _ _ _ => .ok (.Ok ()), fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- Non-triviality witness: an entrypoint that returns `InvalidInstructionData` violates
`AgaveExecutesPoolEntrypointRowFor` on any committed Pool call. -/
theorem agaveExecutesPoolEntrypointRowFor_refutable
    (pool : solana_pubkey.Pubkey) (env : InvocationSyscalls7)
    (infos : Slice solana_account_info.AccountInfo) (dataVec : alloc.vec.Vec U8)
    (st : PhysicalAccountState) :
    ∃ procFn r, ¬ AgaveExecutesPoolEntrypointRowFor procFn pool env r := by
  let ix : solana_instruction.Instruction :=
    { program_id := pool, accounts := alloc.vec.Vec.from [] (by simp), data := dataVec }
  let r : Execution21 := .call ix infos [] st st true (.atom st st)
  refine ⟨fun _ _ _ _ => .ok (.Err .InvalidInstructionData), r, ?_⟩
  intro hRow
  have h := hRow ix infos [] st st true (.atom st st) rfl rfl rfl
  dsimp only at h
  cases Result.ok_injective h

/-! ## 5. Adopted-only root predicate and proved assembly into `ConcreteRoot` -/

/-- The **owner-adopted** per-root Solana runtime rows for a Pool root (`RuntimeFaithfulPool33S`,
`WriteOwnAccountBoundsRow` [11 Dec], `EntryOwner8`, `EntryData`, `EntryLamports`, `ZRowS` [11 Dec],
`ClusterRentMinAt`), with `RootSuccess` (proved by construction in `E2EHarvestCampaignTrace`) and
the three proposed Pool-root rows (`AgaveExecutesPoolEntrypointRow`, `CpiReturnDataAttributionRow`,
`SignedCopyCpiReadbackRow32`) factored out cleanly as explicit separate hypotheses. -/
inductive AdoptedPoolRootRows (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (natives : List NativeVaultSpec)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (env : InvocationSyscalls7) (root : Execution21) : Prop where
  | mk
      (ix : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey)
      (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (hFaith : RuntimeFaithfulPool33S (sp := solanaSpec) env pool infos ix.data.slice u s v w lp root)
      (hWriteBounds : ∀ log, processTraceAt7S (sp := solanaSpec) env pool infos ix.data.slice [] =
          .ok (.Ok (), log) →
        AspisE2E.Sat3.Writes.WriteOwnAccountBoundsRow u s v w lp infos root.pre log)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
      (hEntryLamports : AspisContracts.EntryLamports cellLamports infos root)
      (hZero : ZRowS solanaSpec pool u s v w lp env root)
      (hRent : terminalRoot pool root → ∀ nv ∈ natives, ClusterRentMinAt env nv.rentMin) :
      AdoptedPoolRootRows pool cellBytes cellLamports natives u s v w lp env root

/-- **Proved assembly**: combining the adopted Pool-root rows, `root.RootSuccess` (discharged by
construction for campaign-generated committed transactions), and the three proposed Pool-root
runtime rows yields `ConcreteRoot.poolRoot`. -/
theorem concreteRoot_of_adopted_and_proposed_poolRoot
    {dc : DataCells} {lc : LamportCells} {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {natives : List NativeVaultSpec}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState}
    {env : InvocationSyscalls7} {root : Execution21}
    (hSucc : root.RootSuccess)
    (hAdopted : AdoptedPoolRootRows pool cellBytes cellLamports natives u s v w lp env root)
    (hExec : AgaveExecutesPoolEntrypointRow pool env root)
    (hRetAttr : ∀ ix infos sg b a ok body,
      root = .call ix infos sg b a ok body →
      ∀ log, processTraceAt7S solanaSpec env pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc))
    (hCopyVis : ∀ ix infos sg b a ok body,
      root = .call ix infos sg b a ok body →
      ∀ log, processTraceAt7S solanaSpec env pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 createExecute u s v w lp root.pre log) :
    ConcreteRoot dc lc pool cellBytes cellLamports natives createExecute u s v w lp root := by
  cases hAdopted with
  | mk ix infos sg b a ok body hEq hProg hFaith hWriteBounds hEntryOwner hEntryData hEntryLamports hZero hRent =>
    have hOkTrue : ok = true := by
      rw [hEq] at hSucc
      exact hSucc
    have hProc : (processAt7V solanaSpec.host) env pool infos ix.data.slice = .ok (.Ok ()) :=
      hExec ix infos sg b a ok body hEq hProg hOkTrue
    have hEp : PoolRootEntrypointNoG2 solanaSpec env pool cellBytes cellLamports u s v w lp root :=
      .mk ix infos sg b a ok body hEq hProg hProc hFaith hWriteBounds
        hEntryOwner hEntryData hEntryLamports
    refine .poolRoot env root hSucc hEp hZero hRent ?_ ?_
    · intro ix' infos' sg' b' a' ok' body' hEq' log hTr ixc infosc retc hMem hRet
      exact replyCell_of_cpiReturnDataAttributionRow
        (hRetAttr ix' infos' sg' b' a' ok' body' hEq' log hTr ixc infosc retc hMem hRet)
    · intro ix' infos' sg' b' a' ok' body' hEq' rent hRentAt
      have hSameCall : ix' = ix ∧ infos' = infos := by
        have hInj := hEq'.symm.trans hEq
        cases hInj
        exact ⟨rfl, rfl⟩
      have hProc' : (processAt7V solanaSpec.host) env pool infos' ix'.data.slice = .ok (.Ok ()) := by
        rw [hSameCall.1, hSameCall.2]
        exact hProc
      obtain ⟨log, hLog⟩ :=
        (processAt7V_logged_iff solanaSpec env pool infos' ix'.data.slice (.Ok ())).mp hProc'
      exact terminalCreationCopyVisible_of_signedCopyCpiReadbackRow32 hLog
        (hCopyVis ix' infos' sg' b' a' ok' body' hEq' log hLog) rent hRentAt

/-- Adopted-only root rows: either `AdoptedPoolRootRows` for a Pool root (containing only
owner-adopted rows, with `RootSuccess` and the three proposed runtime rows factored out) or the
standard non-Pool root structural/adopted rows. -/
inductive AdoptedRootRows (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (natives : List NativeVaultSpec)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (env : InvocationSyscalls7) : Execution21 → Prop where
  | poolRoot (root : Execution21)
      (hAdopted : AdoptedPoolRootRows pool cellBytes cellLamports natives u s v w lp env root) :
      AdoptedRootRows pool cellBytes cellLamports natives u s v w lp env root
  | nonPoolRoot
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hNe : ix.program_id ≠ pool)
      (hAll : AllCallsSucceeded (.call ix infos sg b a ok body))
      (hEp : AspisE2E.ForestBase.TreeEndpoints (.call ix infos sg b a ok body))
      (hAtom : AspisE2E.ForestBase.AtomPoolOwnerWrite pool ix.program_id body)
      (hZeroRow : AspisE2E.PortH.G3.ZeroAssignAtomRow pool ix infos sg b a ok body)
      (hGate : AspisE2E.ForestBase.PortS.NestedPoolGateS solanaSpec pool body) :
      AdoptedRootRows pool cellBytes cellLamports natives u s v w lp env
        (.call ix infos sg b a ok body)

/-- Adopted-only transaction rows (no `Thread21`, no `RootSuccess`, no `recordTx` coverage, and
none of the four proposed runtime rows). -/
def AdoptedTxRows (pool system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (natives : List NativeVaultSpec)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (rootEnv : Execution21 → InvocationSyscalls7)
    (t : ObservedTransaction13) : Prop :=
  if t.1.committed then
    AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 ∧
    ∀ r ∈ t.1.instructions, AdoptedRootRows pool cellBytes cellLamports natives u s v w lp (rootEnv r) r
  else FailedTransactionRow43 system t.1

/-- **Proved assembly**: combining `AdoptedTxRows`, the campaign-constructed `Thread21` and
`RootSuccess`, and the three proposed Pool-root runtime rows yields `ConcreteTx`. -/
theorem concreteTx_of_adopted_and_proposed
    {dc : DataCells} {lc : LamportCells} {pool system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {natives : List NativeVaultSpec}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState}
    {rootEnv : Execution21 → InvocationSyscalls7}
    {t : ObservedTransaction13}
    (hAdopted : AdoptedTxRows pool system cellBytes cellLamports natives u s v w lp rootEnv t)
    (hThreadSucc : t.1.committed = true →
      Thread21 t.1.instructions t.1.entry t.1.after ∧ ∀ r ∈ t.1.instructions, r.RootSuccess)
    (hPoolExec : t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv r) r)
    (hRetAttr : t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc))
    (hCopyVis : t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 createExecute u s v w lp r.pre log) :
    ConcreteTx dc lc pool system cellBytes cellLamports natives createExecute u s v w lp t := by
  unfold ConcreteTx
  unfold AdoptedTxRows at hAdopted
  cases hCom : t.1.committed with
  | false =>
    simp only [hCom, Bool.false_eq_true, ↓reduceIte] at hAdopted ⊢
    exact hAdopted
  | true =>
    simp only [hCom, ↓reduceIte] at hAdopted ⊢
    obtain ⟨hPre, hRoots⟩ := hAdopted
    obtain ⟨hTh, hSuccs⟩ := hThreadSucc hCom
    refine ⟨hPre, hTh, fun r hr => ?_⟩
    cases hRoots r hr with
    | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate =>
      exact .nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate
    | poolRoot _ hPool =>
      have hProgEq : ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool := by
        cases hPool with
        | mk ix0 infos0 sg0 b0 a0 ok0 body0 hEq0 hProg0 _ _ _ _ _ _ _ =>
          intro ix infos sg b a ok body hEq
          have hInj := hEq.symm.trans hEq0
          cases hInj
          exact hProg0
      exact concreteRoot_of_adopted_and_proposed_poolRoot (hSuccs r hr) hPool
        (hPoolExec hCom r hr)
        (fun ix infos sg b a ok body hEq log hTr =>
          hRetAttr hCom r hr ix infos sg b a ok body hEq (hProgEq ix infos sg b a ok body hEq) log hTr)
        (fun ix infos sg b a ok body hEq log hTr =>
          hCopyVis hCom r hr ix infos sg b a ok body hEq (hProgEq ix infos sg b a ok body hEq) log hTr)

#print axioms concreteTx_of_adopted_and_proposed

#print axioms balanceFootprint_of_preprocessFeePayerOwnerRow
#print axioms preprocessFeePayerOwnerRow_sat
#print axioms preprocessFeePayerOwnerRow_refutable
#print axioms terminalCreationCopyVisible_of_signedCopyCpiReadbackRow32
#print axioms signedCopyCpiReadbackRow32_sat
#print axioms signedCopyCpiReadbackRow32_refutable
#print axioms replyCell_of_cpiReturnDataAttributionRow
#print axioms cpiReturnDataAttributionRowFor_sat
#print axioms cpiReturnDataAttributionRowFor_refutable
#print axioms agaveExecutesPoolEntrypointRowFor_sat
#print axioms agaveExecutesPoolEntrypointRowFor_refutable
#print axioms concreteRoot_of_adopted_and_proposed_poolRoot

end AspisE2E.PortH.ProposedRuntime
