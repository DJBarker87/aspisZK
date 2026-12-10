import E2ENativeExhaustedJoin
import E2ENativeWithdrawNonVacuity

/-!
# E2ENativeMultiIxSolvency — Multi-Instruction Transaction Class, Exhaustiveness, and Lifted Sequence Solvency (Finding 2)

Resolves **Finding 2** (`docs/end-to-end/E2E-EXH.md`): a single committed Solana transaction
`t : ObservedTransaction13` can contain **multiple top-level instructions** `t.1.instructions :
List Execution21` that touch `vaultKey` (for example, a foreign System donation followed by a
Pool `ASQ8` native withdrawal, or two Pool instructions in one transaction), which no single
1-step `NativeObservedTxClass` constructor can represent.

This module:
1. Defines `VaultProjectedNativeIxClass` over a single top-level instruction `e : Execution21`
   (reusing `VaultProjectedNativeTxClass` on the single-instruction wrapper `ixAsObservedTx e`).
2. Defines `VaultProjectedMultiIxTxClass` over a transaction's **list of instructions**
   `t.1.instructions` threaded in order by `AspisRefine.Payment.Thread21` from `t.1.entry` to
   `t.1.tentative` (plus aborted rollback and preprocessing vault preservation).
3. Proves instruction-list and multi-instruction transaction additive solvency:
   - `ix_list_solvency_additive`
   - `multiIx_tx_solvency_additive`
   - `multiIx_sequence_solvency_additive` (both per-transaction summed deltas and flattened
     instruction deltas `txIxDeltas.flatten`).
4. Proves per-instruction and multi-instruction transaction dispatch exhaustiveness directly from
   `pool_call_exhaustiveness_vault_projected` (removing the single-Pool-vault-step restriction of
   Finding 2):
   - `ix_exhaustiveness_vault_projected`
   - `multiIx_tx_exhaustiveness_vault_projected`
   - `multiIx_sequence_solvency_from_runtime`
5. Exhibits concrete non-vacuity `multiIx_two_vault_ops_in_one_tx_nonvacuous`: ONE committed
   transaction containing **two** vault-touching top-level instructions in sequence — a foreign
   System donation (+5,000,000 lamports: `890_880 → 5_890_880`) followed by the real-shaped
   15-account Native SOL withdrawal (`E2ENativeWithdrawNonVacuity`, -2,000,000 lamports:
   `5_890_880 → 3_890_880`, with `payer` debited 5,000 lamports) — satisfying
   `VaultProjectedMultiIxTxClass` and `multiIx_sequence_solvency_additive`.

Zero `sorry`, zero `native_decide`, zero new axioms, zero edits outside `proofs/end-to-end/`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.Exhaustiveness

open Aeneas Aeneas.Std Result AspisX2
open AspisRefine.Payment AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13

attribute [local instance] Classical.propDecidable

/-! ## 1. Per-Instruction and Multi-Instruction Transaction Classes -/

/-- Wraps a single top-level instruction `e : Execution21` as a committed single-instruction
`ObservedTransaction13` transitioning from `e.pre` to `e.post`. -/
def ixAsObservedTx (e : Execution21) : ObservedTransaction13 :=
  ({ instructions := [e]
     before := e.pre
     entry := e.pre
     tentative := e.post
     rolledBack := e.pre
     committed := true }, [])

@[simp] theorem ixAsObservedTx_committed (e : Execution21) :
    (ixAsObservedTx e).1.committed = true := rfl

@[simp] theorem ixAsObservedTx_before (e : Execution21) :
    (ixAsObservedTx e).1.before = e.pre := rfl

@[simp] theorem ixAsObservedTx_after (e : Execution21) :
    (ixAsObservedTx e).1.after = e.post := rfl

theorem txNoCallTo_ixAsObservedTx (program_id : solana_pubkey.Pubkey) (e : Execution21) :
    txNoCallTo program_id (ixAsObservedTx e).1 ↔ executionNoCallTo program_id e := by
  simp [txNoCallTo, ixAsObservedTx]

/-- Vault-projected classification of a single top-level instruction `e : Execution21` with
note-unit delta `(dep, wit)`. Covers all 4 active native Pool instructions (`nativeDeposit`,
`nativeWithdraw`, `nativeTransferFee`, `nativeWithdrawFee`), non-Pool instructions obeying
`nativeVaultOutsideRuleV2` (`outsideDonation`), and vault-preserving instructions (`nonVaultTx`). -/
def VaultProjectedNativeIxClass
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (e : Execution21) (dep wit : Nat) : Prop :=
  VaultProjectedNativeTxClass program_id vaultKey rentMin (ixAsObservedTx e) dep wit

/-- Multi-instruction transaction class over `t.1.instructions : List Execution21`:
- If `t` aborts (`committed = false`), rollback preserves `vaultKey` and `ixDeltas = []`.
- If `t` commits (`committed = true`), validator fee/nonce preprocessing preserves `vaultKey`
  (`t.1.entry vaultKey = t.1.before vaultKey`), the top-level instructions in `t.1.instructions`
  thread physical states in order from `t.1.entry` to `t.1.tentative` (`Thread21`), and every
  instruction `e_j` lies in `VaultProjectedNativeIxClass` with delta `ixDeltas[j]`. -/
inductive VaultProjectedMultiIxTxClass
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (ixDeltas : List (Nat × Nat)) : Prop where
  | aborted
      (hAborted : t.1.committed = false)
      (hRollback : t.1.rolledBack vaultKey = t.1.before vaultKey)
      (hNil : ixDeltas = []) :
      VaultProjectedMultiIxTxClass program_id vaultKey rentMin t ixDeltas
  | committed
      (hCommitted : t.1.committed = true)
      (hPreprocess : t.1.entry vaultKey = t.1.before vaultKey)
      (hThread : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (hIxs : List.Forall₂
        (fun e dw => VaultProjectedNativeIxClass program_id vaultKey rentMin e dw.1 dw.2)
        t.1.instructions ixDeltas) :
      VaultProjectedMultiIxTxClass program_id vaultKey rentMin t ixDeltas

/-! ## 2. Additive Helpers for Composed / Flattened Instruction Deltas -/

theorem sumDeposited_append (xs ys : List (Nat × Nat)) :
    sumDeposited (xs ++ ys) = sumDeposited xs + sumDeposited ys := by
  induction xs with
  | nil => simp [sumDeposited]
  | cons p rest ih => simp [sumDeposited, ih, Nat.add_assoc]

theorem sumWithdrawn_append (xs ys : List (Nat × Nat)) :
    sumWithdrawn (xs ++ ys) = sumWithdrawn xs + sumWithdrawn ys := by
  induction xs with
  | nil => simp [sumWithdrawn]
  | cons p rest ih => simp [sumWithdrawn, ih, Nat.add_assoc]

theorem sumDeposited_map_eq_flatten (dss : List (List (Nat × Nat))) :
    sumDeposited (dss.map fun ds => (sumDeposited ds, sumWithdrawn ds)) =
      sumDeposited dss.flatten := by
  induction dss with
  | nil => simp [sumDeposited]
  | cons ds rest ih => simp [sumDeposited, sumDeposited_append, ih]

theorem sumWithdrawn_map_eq_flatten (dss : List (List (Nat × Nat))) :
    sumWithdrawn (dss.map fun ds => (sumDeposited ds, sumWithdrawn ds)) =
      sumWithdrawn dss.flatten := by
  induction dss with
  | nil => simp [sumWithdrawn]
  | cons ds rest ih => simp [sumWithdrawn, sumWithdrawn_append, ih]

/-! ## 3. Lifted Solvency Theorems (Instruction List → Multi-Ix Transaction → Transaction Sequence) -/

/-- Additive solvency over an ordered, `Thread21`-threaded list of top-level instructions. -/
theorem ix_list_solvency_additive
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (es : List Execution21) (ds : List (Nat × Nat))
    (s0 s1 : PhysicalAccountState)
    (hRentPos : 0 < rentMin)
    (hShape0 : NativeVaultShape program_id (s0 vaultKey))
    (hRent0 : rentMin ≤ (s0 vaultKey).copied_lamports.val)
    (hThread : Thread21 es s0 s1)
    (hIxs : List.Forall₂
      (fun e dw => VaultProjectedNativeIxClass program_id vaultKey rentMin e dw.1 dw.2) es ds) :
    NativeVaultShape program_id (s1 vaultKey) ∧
    rentMin ≤ (s1 vaultKey).copied_lamports.val ∧
    (s0 vaultKey).copied_lamports.val + sumDeposited ds * NATIVE_SOL_UNIT ≤
      (s1 vaultKey).copied_lamports.val + sumWithdrawn ds * NATIVE_SOL_UNIT := by
  induction hIxs generalizing s0 with
  | nil =>
    cases hThread
    exact ⟨hShape0, hRent0, by simp [sumDeposited, sumWithdrawn]⟩
  | @cons e dw restEs restDs hCls hRest ih =>
    cases hThread with
    | cons _ _ _ _ hPre hTail =>
      have hShapePre : NativeVaultShape program_id ((ixAsObservedTx e).1.before vaultKey) := by
        simpa [ixAsObservedTx, hPre] using hShape0
      have hRentPre : rentMin ≤ ((ixAsObservedTx e).1.before vaultKey).copied_lamports.val := by
        simpa [ixAsObservedTx, hPre] using hRent0
      obtain ⟨hShapeMid, hRentMid, hStep⟩ :=
        vault_projected_layer2_all_kinds_additive program_id vaultKey rentMin dw.1 dw.2
          (ixAsObservedTx e) hRentPos hCls hShapePre hRentPre
      simp only [ixAsObservedTx_before, ixAsObservedTx_after, hPre] at hShapeMid hRentMid hStep
      obtain ⟨hShapeEnd, hRentEnd, hTailSolv⟩ := ih e.post hShapeMid hRentMid hTail
      refine ⟨hShapeEnd, hRentEnd, ?_⟩
      simp only [sumDeposited, sumWithdrawn, Nat.add_mul]
      omega

/-- Additive solvency for a single multi-instruction transaction `t` in `VaultProjectedMultiIxTxClass`. -/
theorem multiIx_tx_solvency_additive
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (ixDeltas : List (Nat × Nat))
    (hRentPos : 0 < rentMin)
    (hShape0 : NativeVaultShape program_id (t.1.before vaultKey))
    (hRent0 : rentMin ≤ (t.1.before vaultKey).copied_lamports.val)
    (hCls : VaultProjectedMultiIxTxClass program_id vaultKey rentMin t ixDeltas) :
    NativeVaultShape program_id (t.1.after vaultKey) ∧
    rentMin ≤ (t.1.after vaultKey).copied_lamports.val ∧
    (t.1.before vaultKey).copied_lamports.val + sumDeposited ixDeltas * NATIVE_SOL_UNIT ≤
      (t.1.after vaultKey).copied_lamports.val + sumWithdrawn ixDeltas * NATIVE_SOL_UNIT := by
  cases hCls with
  | aborted hAborted hRollback hNil =>
    have hAfterEq : t.1.after vaultKey = t.1.before vaultKey := by
      simp [Transaction21.after, hAborted, hRollback]
    rw [hAfterEq, hNil]
    exact ⟨hShape0, hRent0, by simp [sumDeposited, sumWithdrawn]⟩
  | committed hCommitted hPreprocess hThread hIxs =>
    have hAfterEq : t.1.after vaultKey = t.1.tentative vaultKey := by
      simp [Transaction21.after, hCommitted]
    have hShapeEntry : NativeVaultShape program_id (t.1.entry vaultKey) := by
      rw [hPreprocess]; exact hShape0
    have hRentEntry : rentMin ≤ (t.1.entry vaultKey).copied_lamports.val := by
      rw [hPreprocess]; exact hRent0
    obtain ⟨hShapeTent, hRentTent, hSolv⟩ :=
      ix_list_solvency_additive program_id vaultKey rentMin t.1.instructions ixDeltas
        t.1.entry t.1.tentative hRentPos hShapeEntry hRentEntry hThread hIxs
    rw [hAfterEq]
    rw [hPreprocess] at hSolv
    exact ⟨hShapeTent, hRentTent, hSolv⟩

/-- **Lifted Multi-Instruction Sequence Solvency Theorem (Finding 2)**:
For any finite sequence `ts : List ObservedTransaction13` threaded by `Transactions13 ts before after`
where every transaction `t_i` satisfies `VaultProjectedMultiIxTxClass` over its ordered list of
top-level instructions `t_i.1.instructions` (allowing arbitrarily many vault-touching top-level
instructions per transaction), `NativeVaultShape` and `rentMin ≤ lamports` are preserved and
`NativeAdditiveSolvencyConclusion` holds both over per-transaction net deltas and over the
flattened instruction-level delta list `txIxDeltas.flatten`. -/
theorem multiIx_sequence_solvency_additive
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ts : List ObservedTransaction13) (txIxDeltas : List (List (Nat × Nat)))
    (before after : PhysicalAccountState)
    (hRentPos : 0 < rentMin)
    (hInitShape : NativeVaultShape program_id (before vaultKey))
    (hInitRent : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : Transactions13 ts before after)
    (hClasses : List.Forall₂
      (VaultProjectedMultiIxTxClass program_id vaultKey rentMin) ts txIxDeltas) :
    NativeVaultShape program_id (after vaultKey) ∧
    rentMin ≤ (after vaultKey).copied_lamports.val ∧
    NativeAdditiveSolvencyConclusion vaultKey
      (txIxDeltas.map fun ds => (sumDeposited ds, sumWithdrawn ds)) before after ∧
    NativeAdditiveSolvencyConclusion vaultKey txIxDeltas.flatten before after := by
  have hMain :
      NativeVaultShape program_id (after vaultKey) ∧
      rentMin ≤ (after vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey
        (txIxDeltas.map fun ds => (sumDeposited ds, sumWithdrawn ds)) before after := by
    induction hClasses generalizing before with
    | nil =>
      cases hThread
      exact ⟨hInitShape, hInitRent, by simp [NativeAdditiveSolvencyConclusion, sumDeposited, sumWithdrawn]⟩
    | @cons t ixDs restTs restDss hCls hRest ih =>
      obtain ⟨hPreEq, hTailThread⟩ := hThread
      subst hPreEq
      obtain ⟨hShapeMid, hRentMid, hStep⟩ :=
        multiIx_tx_solvency_additive program_id vaultKey rentMin t ixDs hRentPos
          hInitShape hInitRent hCls
      obtain ⟨hShapeEnd, hRentEnd, hTailSolv⟩ := ih t.1.after hShapeMid hRentMid hTailThread
      refine ⟨hShapeEnd, hRentEnd, ?_⟩
      unfold NativeAdditiveSolvencyConclusion at hTailSolv ⊢
      simp only [List.map_cons, sumDeposited, sumWithdrawn, Nat.add_mul]
      omega
  refine ⟨hMain.1, hMain.2.1, hMain.2.2, ?_⟩
  unfold NativeAdditiveSolvencyConclusion at hMain ⊢
  rw [← sumDeposited_map_eq_flatten, ← sumWithdrawn_map_eq_flatten]
  exact hMain.2.2

/-! ## 4. Multi-Instruction Runtime Model and Dispatch Exhaustiveness -/

/-- Named per-instruction runtime model for one top-level instruction `e : Execution21`:
either `e` makes no call to `program_id` and obeys the adopted Solana ownership rule
`nativeVaultOutsideRuleV2`, or `e` is a top-level Pool invocation executing
`AspisX2.processor.process_instruction` with `RuntimePoolVaultEffect` on `ixAsObservedTx e`. -/
structure RuntimeIxExecutionModel
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (e : Execution21) : Prop where
  pkNe : PubkeyNeContract
  pkEq : PubkeyEqContract
  vecEmpty : VecIsEmptyContract
  hOutside :
    AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2
      program_id vaultKey true (executionNoCallTo program_id e) e.pre e.post
  hPoolCall :
    ¬ executionNoCallTo program_id e →
    ∃ (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8),
      processor.process_instruction program_id accounts instruction_data = .ok (.Ok ()) ∧
      RuntimePoolVaultEffect program_id vaultKey rentMin (ixAsObservedTx e) accounts instruction_data

/-- Named multi-instruction transaction runtime model (lifts the single-Pool-vault-step restriction
of Finding 2):
- R1: aborted transactions roll back `vaultKey`;
- Preprocessing preserves `vaultKey` (covered by `RUNTIME_CUSTODY21.preprocess13`);
- Committed `t.1.instructions` are state-threaded by `Thread21`;
- Every top-level instruction `e ∈ t.1.instructions` obeys `RuntimeIxExecutionModel`. -/
structure RuntimeMultiIxTxModel
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) : Prop where
  hRollback : RuntimeAbortedRollback vaultKey t
  hPreprocess : t.1.committed = true → t.1.entry vaultKey = t.1.before vaultKey
  hThread : t.1.committed = true → Thread21 t.1.instructions t.1.entry t.1.tentative
  hIxs : t.1.committed = true →
    ∀ e ∈ t.1.instructions, RuntimeIxExecutionModel program_id vaultKey rentMin e

/-- Per-instruction exhaustiveness: every top-level instruction obeying `RuntimeIxExecutionModel`
falls into `VaultProjectedNativeIxClass` (via `pool_call_exhaustiveness_vault_projected`). -/
theorem ix_exhaustiveness_vault_projected
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (e : Execution21)
    (hRt : RuntimeIxExecutionModel program_id vaultKey rentMin e) :
    ∃ dep wit, VaultProjectedNativeIxClass program_id vaultKey rentMin e dep wit := by
  by_cases hNo : executionNoCallTo program_id e
  · have hTxNo : txNoCallTo program_id (ixAsObservedTx e).1 :=
      (txNoCallTo_ixAsObservedTx program_id e).mpr hNo
    exact ⟨0, 0, .outsideDonation rfl hTxNo (by
      intro hCom _ hOwn hData hPos
      exact hRt.hOutside hCom hNo hOwn hData hPos) rfl rfl⟩
  · obtain ⟨accounts, data, hOk, hEff⟩ := hRt.hPoolCall hNo
    exact pool_call_exhaustiveness_vault_projected hRt.pkNe hRt.pkEq hRt.vecEmpty
      program_id vaultKey rentMin (ixAsObservedTx e) accounts data rfl hOk hEff

/-- Multi-instruction transaction exhaustiveness: every transaction obeying `RuntimeMultiIxTxModel`
(with arbitrarily many vault-touching top-level instructions) falls into
`VaultProjectedMultiIxTxClass` for the derived instruction-level delta list `ixDeltas`. -/
theorem multiIx_tx_exhaustiveness_vault_projected
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13)
    (hRt : RuntimeMultiIxTxModel program_id vaultKey rentMin t) :
    ∃ ixDeltas, VaultProjectedMultiIxTxClass program_id vaultKey rentMin t ixDeltas := by
  cases hCom : t.1.committed with
  | false =>
    exact ⟨[], .aborted hCom (hRt.hRollback hCom) rfl⟩
  | true =>
    have hList : ∀ (es : List Execution21),
        (∀ e ∈ es, RuntimeIxExecutionModel program_id vaultKey rentMin e) →
        ∃ ds : List (Nat × Nat), List.Forall₂
          (fun e dw => VaultProjectedNativeIxClass program_id vaultKey rentMin e dw.1 dw.2) es ds := by
      intro es
      induction es with
      | nil => intro _; exact ⟨[], List.Forall₂.nil⟩
      | cons e rest ih =>
        intro hAll
        obtain ⟨dep, wit, hHead⟩ :=
          ix_exhaustiveness_vault_projected program_id vaultKey rentMin e
            (hAll e (List.mem_cons_self ..))
        obtain ⟨restDs, hTail⟩ :=
          ih (fun e' he' => hAll e' (List.mem_cons_of_mem e he'))
        exact ⟨(dep, wit) :: restDs, List.Forall₂.cons hHead hTail⟩
    obtain ⟨ixDeltas, hIxs⟩ := hList t.1.instructions (hRt.hIxs hCom)
    exact ⟨ixDeltas, .committed hCom (hRt.hPreprocess hCom) (hRt.hThread hCom) hIxs⟩

/-- Full multi-instruction sequence solvency derived directly from `RuntimeMultiIxTxModel`
(no class-membership hypothesis, and no single-vault-instruction-per-tx restriction). -/
theorem multiIx_sequence_solvency_from_runtime
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ts : List ObservedTransaction13)
    (before after : PhysicalAccountState)
    (hRentPos : 0 < rentMin)
    (hInitShape : NativeVaultShape program_id (before vaultKey))
    (hInitRent : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : Transactions13 ts before after)
    (hRuntime : ∀ t ∈ ts, RuntimeMultiIxTxModel program_id vaultKey rentMin t) :
    ∃ txIxDeltas : List (List (Nat × Nat)),
      List.Forall₂ (VaultProjectedMultiIxTxClass program_id vaultKey rentMin) ts txIxDeltas ∧
      NativeVaultShape program_id (after vaultKey) ∧
      rentMin ≤ (after vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey txIxDeltas.flatten before after := by
  have hBuild : ∀ (l : List ObservedTransaction13),
      (∀ t ∈ l, RuntimeMultiIxTxModel program_id vaultKey rentMin t) →
      ∃ dss : List (List (Nat × Nat)),
        List.Forall₂ (VaultProjectedMultiIxTxClass program_id vaultKey rentMin) l dss := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], List.Forall₂.nil⟩
    | cons t rest ih =>
      intro hAll
      obtain ⟨ds, hHead⟩ :=
        multiIx_tx_exhaustiveness_vault_projected program_id vaultKey rentMin t
          (hAll t (List.mem_cons_self ..))
      obtain ⟨restDss, hTail⟩ := ih (fun t' ht' => hAll t' (List.mem_cons_of_mem t ht'))
      exact ⟨ds :: restDss, List.Forall₂.cons hHead hTail⟩
  obtain ⟨txIxDeltas, hClasses⟩ := hBuild ts hRuntime
  obtain ⟨hShape, hRent, _, hFlat⟩ :=
    multiIx_sequence_solvency_additive program_id vaultKey rentMin ts txIxDeltas before after
      hRentPos hInitShape hInitRent hThread hClasses
  exact ⟨txIxDeltas, hClasses, hShape, hRent, hFlat⟩

/-! ## 5. Concrete 2-Vault-Touching-Instructions-in-One-Tx Non-Vacuity Exhibit -/

/-- **Concrete Multi-Instruction Non-Vacuity (Finding 2 Witness)**:
Exhibits a single committed transaction `tx` containing **TWO** vault-touching top-level
instructions in `tx.1.instructions`:
1. `eDonate`: a foreign non-Pool System donation crediting `vaultKey` by `+5_000_000` lamports
   (`890_880 → 5_890_880`);
2. `eWithdraw`: the real-shaped 15-account Native SOL withdrawal (`E2ENativeWithdrawNonVacuity`,
   `wit = 2` = `-2_000_000` lamports: `5_890_880 → 3_890_880`, with `payer` debited 5,000 lamports).

Instantiates `VaultProjectedMultiIxTxClass` with `ixDeltas = [(0, 0), (0, 2)]` and
`multiIx_sequence_solvency_additive` on `[tx]` (starting from `890_880` and ending at `3_890_880`). -/
theorem multiIx_two_vault_ops_in_one_tx_nonvacuous
    {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (program_id sysId : solana_pubkey.Pubkey)
    (a : Fin 15 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtime1 : R) (host host1 hostOut : H)
    (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (header : history.RootPageHeaderV1)
    (masterBytes : Array U8 32#usize)
    (marker readyMarker : nullifier.PlannedPairForestNullifierMarkerV1)
    (createdLen : Option Usize)
    (verified : pair_forest.TerminalVerifiedV1)
    (emptyVec : alloc.vec.Vec U8) (hEmptyVec : emptyVec.deref.val = [])
    (lam0 : Fin 15 → U64)
    (hLamAll : ∀ i : Fin 15, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lam0 i))
    (hLam11 : lam0 11 = 5890880#u64)
    (hLam12 : lam0 12 = 1000000#u64)
    (hLam5 : lam0 5 = 10000000#u64)
    (hPub : inputs.request.public = .Withdrawal pub)
    (hPubAmt : pub.amount = 2#u32)
    (hIsW : inputs.withdrawal = true) (hNoFee : inputs.has_fee = false)
    (hIndexOne : inputs.lane.tree.next_leaf_index = 1#u64)
    (hNextZero : inputs.hints.next_page = 0#u8)
    (hDestBytes : solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok (a 12).key)
    (hHintsVault : pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints =
      .ok { vault_authority := 0#u8, vault_token_account := 0#u8 })
    (hVOwn : (a 11).owner = program_id)
    (hVExec : (a 11).executable = false)
    (hVSig : (a 11).is_signer = false)
    (hVWr : (a 11).is_writable = true)
    (hVEmpty : solana_account_info.AccountInfo.data_is_empty (a 11) = .ok true)
    (hDOwn : (a 12).owner = sysId)
    (hDEmpty : solana_account_info.AccountInfo.data_is_empty (a 12) = .ok true)
    (hDWr : (a 12).is_writable = true)
    (hDExec : (a 12).executable = false)
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hAddr : vault.native_vault_address_ok_v1 program_id (a 0).key (a 11).key
      (some { vault_authority := 0#u8, vault_token_account := 0#u8 }) = .ok true)
    (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
    (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (hTrW : account_write.transfer_lamports_v1 (a 11) (a 12) 2000000#u64 = .ok (.Ok ()))
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id (Entry15 a) wire = .ok (.Ok inputs))
    (hPage : pair_forest.validate_lane_current_page program_id (a 2) (a 3) inputs.lane true
      (some inputs.hints.current_page) = .ok (.Ok header))
    (hPayer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()))
    (hCarrier : pair_forest.require_delivery_carrier_v1 program_id (a 14) inputs.request = .ok (.Ok ()))
    (hMarkerPlan : ∀ (tk : aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind)
        (nf : Array aspis_core.field.M31 8#usize),
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind
        inputs.request.public = .ok tk →
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok nf →
      nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program_id (a 4)
        { transition_kind := tk, pool := masterBytes,
          deployment_domain := inputs.master.identity.deployment_domain,
          nullifier := nf,
          retained_anchor_sequence := inputs.checkpoint.checkpoint_sequence,
          retained_anchor_root := inputs.checkpoint.global_root,
          verifier_profile := inputs.request.verifier_profile,
          verifier_release := inputs.request.verifier_release } = .ok (.Ok marker))
    (hMarkerCreate : processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime
      program_id (a 0)
      (Array.to_slice (Array.make 3#usize [
        pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
        Array.to_slice inputs.master.identity.asset_mint,
        Array.to_slice (Array.make 1#usize [inputs.master.bump])]))
      (a 4) (a 5) (a 6) marker rent = .ok (.Ok (readyMarker, createdLen), runtime1))
    (hVerify : pair_forest.verify_terminal_v1 hostInst program_id (Entry15 a) inputs
      (LayoutNative15 header) slot host = .ok (.Ok verified, host1))
    (hWrite : pair_forest.write_terminal_accounts_v1 (Entry15 a) (LayoutNative15 header)
      inputs.lane verified readyMarker.encoded_marker createdLen = .ok (.Ok ()))
    (hSetRet : hostInst.set_return_data host1 (Array.to_slice verified.result_bytes) = .ok hostOut) :
    let mid : PhysicalAccountState := fun k =>
      if h : ∃ i : Fin 15, (a i).key = k then
        let i := Classical.choose h
        { copied_owner := if i = 11 then program_id else sysId
          copied_lamports := lam0 i
          copied_data := emptyVec }
      else
        { copied_owner := sysId, copied_lamports := 0#u64, copied_data := emptyVec }
    let before : PhysicalAccountState := fun k =>
      if k = (a 11).key then
        { copied_owner := program_id, copied_lamports := 890880#u64, copied_data := emptyVec }
      else mid k
    let after : PhysicalAccountState := fun k =>
      if k = (a 5).key then
        { mid k with copied_lamports := 9995000#u64 }
      else
        concreteNativePost (a 11) (a 12) 2000000#u64 mid k
    let eDonate : Execution21 := Execution21.atom before mid
    let eWithdraw : Execution21 := Execution21.atom mid after
    let tx : ObservedTransaction13 :=
      ({ instructions := [eDonate, eWithdraw]
         before := before, entry := before,
         tentative := after, rolledBack := before, committed := true }, [])
    tx.1.instructions.length = 2 ∧
    VaultProjectedMultiIxTxClass program_id (a 11).key 890880 tx [(0, 0), (0, 2)] ∧
    NativeVaultShape program_id (after (a 11).key) ∧
    890880 ≤ (after (a 11).key).copied_lamports.val ∧
    NativeAdditiveSolvencyConclusion (a 11).key [(0, 0), (0, 2)] before after ∧
    (before (a 11).key).copied_lamports.val = 890880 ∧
    (mid (a 11).key).copied_lamports.val = 5890880 ∧
    (after (a 11).key).copied_lamports.val = 3890880 := by
  intro mid before after eDonate eWithdraw tx
  obtain ⟨hClsW, _, _, _, hAfterVaultLam, _, _, _⟩ :=
    vault_projected_nativeWithdraw_nonvacuous_real15 inst hostInst eqRow bytesRow program_id sysId
      a unique wire slot rent runtime runtime1 host host1 hostOut inputs pub header masterBytes
      marker readyMarker createdLen verified emptyVec hEmptyVec lam0 hLamAll hLam11 hLam12 hLam5
      hPub hPubAmt hIsW hNoFee hIndexOne hNextZero hDestBytes hHintsVault
      hVOwn hVExec hVSig hVWr hVEmpty hDOwn hDEmpty hDWr hDExec
      hNat hAddr hSysId hRent hTrW hMasterBytes hLoad hPage hPayer hCarrier hMarkerPlan
      hMarkerCreate hVerify hWrite hSetRet
  have hMid11 : mid (a 11).key =
      { copied_owner := program_id, copied_lamports := 5890880#u64, copied_data := emptyVec } := by
    have hex : ∃ j : Fin 15, (a j).key = (a 11).key := ⟨11, rfl⟩
    dsimp only [mid]
    rw [dif_pos hex]
    have hj : Classical.choose hex = 11 := unique (Classical.choose_spec hex)
    rw [hj, hLam11]; simp
  have hDonateNo : txNoCallTo program_id (ixAsObservedTx eDonate).1 := by
    intro e he
    simp only [ixAsObservedTx, List.mem_singleton] at he
    subst he; trivial
  have hDonateRule : AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2
      program_id (a 11).key (ixAsObservedTx eDonate).1.committed
      (txNoCallTo program_id (ixAsObservedTx eDonate).1)
      (ixAsObservedTx eDonate).1.before (ixAsObservedTx eDonate).1.after := by
    intro _ _ _ _ _
    simp only [ixAsObservedTx_before, ixAsObservedTx_after, eDonate, Execution21.pre, Execution21.post,
      hMid11]
    refine ⟨trivial, hEmptyVec, ?_⟩
    dsimp only [before]
    rw [if_pos rfl]
    show (890880#u64).val ≤ (5890880#u64).val
    decide
  have hIxDonate : VaultProjectedNativeIxClass program_id (a 11).key 890880 eDonate 0 0 :=
    .outsideDonation rfl hDonateNo hDonateRule rfl rfl
  -- Transfer `hClsW` (over `{ instructions := [], before := mid, tentative := after, ... }`)
  -- to `ixAsObservedTx eWithdraw` (same `committed = true`, `before = mid`, `after = after`):
  have hIxWithdraw : VaultProjectedNativeIxClass program_id (a 11).key 890880 eWithdraw 0 2 := by
    cases hClsW with
    | nativeWithdraw inst' hostInst' pkNe' pkEq' accs' wire' slot' rent' rt' rtO' h' hO' post'
        inp' pub' ma' va' da' lay' wp' _ hRow' hRentEq' hBefore' hEntry' hLoad' hM0' hNat' hPub'
        hNoFee' hLay' hWPlan' hVIdx' hDIdx' hVK' hDep' hWit' hAfterV' =>
      exact .nativeWithdraw inst' hostInst' pkNe' pkEq' accs' wire' slot' rent' rt' rtO' h' hO' post'
        inp' pub' ma' va' da' lay' wp' rfl hRow' hRentEq' hBefore' hEntry' hLoad' hM0' hNat' hPub'
        hNoFee' hLay' hWPlan' hVIdx' hDIdx' hVK' hDep' hWit' hAfterV'
    | nativeDeposit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hW _ _ => simp at hW
    | nativeTransferFee inst' hostInst' pkNe' pkEq' accs' wire' slot' rent' rt' rtO' h' hO' post'
        inp' pub' ma' va' pa' lay' fp' _ hRow' hRentEq' hBefore' hEntry' hLoad' hM0' hNat' hPub'
        hNotW' hFee' hLay' hFPlan' hVIdx' hPIdx' hVK' hDep' hWit' hAfterV' =>
      exact .nativeTransferFee inst' hostInst' pkNe' pkEq' accs' wire' slot' rent' rt' rtO' h' hO' post'
        inp' pub' ma' va' pa' lay' fp' rfl hRow' hRentEq' hBefore' hEntry' hLoad' hM0' hNat' hPub'
        hNotW' hFee' hLay' hFPlan' hVIdx' hPIdx' hVK' hDep' hWit' hAfterV'
    | nativeWithdrawFee inst' hostInst' pkNe' pkEq' accs' wire' slot' rent' rt' rtO' h' hO' post'
        inp' pub' ma' va' da' pa' lay' wp' fp' _ hRow' hRentEq' hBefore' hEntry' hLoad' hM0' hNat'
        hPub' hIsW' hFee' hLay' hWPlan' hFPlan' hVIdx' hDIdx' hPIdx' hVK' hAlias' hDep' hWit' hAfterV' =>
      exact .nativeWithdrawFee inst' hostInst' pkNe' pkEq' accs' wire' slot' rent' rt' rtO' h' hO' post'
        inp' pub' ma' va' da' pa' lay' wp' fp' rfl hRow' hRentEq' hBefore' hEntry' hLoad' hM0' hNat'
        hPub' hIsW' hFee' hLay' hWPlan' hFPlan' hVIdx' hDIdx' hPIdx' hVK' hAlias' hDep' hWit' hAfterV'
    | outsideDonation _ _ _ _ hW => simp at hW
    | nonVaultTx _ _ _ hW => simp at hW
    | failedTx hAb _ _ _ => simp at hAb
  have hThreadIx : Thread21 tx.1.instructions tx.1.entry tx.1.tentative :=
    Thread21.cons eDonate [eWithdraw] before after rfl
      (Thread21.cons eWithdraw [] mid after rfl (Thread21.nil after))
  have hMultiCls : VaultProjectedMultiIxTxClass program_id (a 11).key 890880 tx [(0, 0), (0, 2)] :=
    .committed rfl rfl hThreadIx (List.Forall₂.cons hIxDonate (List.Forall₂.cons hIxWithdraw List.Forall₂.nil))
  have hInitShape : NativeVaultShape program_id (before (a 11).key) := by
    dsimp only [before]; rw [if_pos rfl]; exact ⟨rfl, hEmptyVec⟩
  have hInitRent : 890880 ≤ (before (a 11).key).copied_lamports.val := by
    dsimp only [before]; rw [if_pos rfl]; dsimp only; decide
  have hSolv := multiIx_sequence_solvency_additive program_id (a 11).key 890880
    [tx] [[(0, 0), (0, 2)]] before after (by decide : 0 < 890880) hInitShape hInitRent
    ⟨rfl, rfl⟩ (List.Forall₂.cons hMultiCls List.Forall₂.nil)
  have hBeforeLam : (before (a 11).key).copied_lamports.val = 890880 := by
    dsimp only [before]; rw [if_pos rfl]; dsimp only; decide
  have hMidLam : (mid (a 11).key).copied_lamports.val = 5890880 := by
    rw [hMid11]; dsimp only; decide
  exact ⟨rfl, hMultiCls, hSolv.1, hSolv.2.1, by simpa using hSolv.2.2.2,
    hBeforeLam, hMidLam, hAfterVaultLam⟩

end AspisE2E.Exhaustiveness
end
