import E2ETheoremA2

/-!
# E2ETheoremA3 — Theorem A3: Reachable Pre-Existing Pool States from Deployment (Repair of Finding F-5)

Extends `AspisE2E.TheoremA.theoremA2` (which is kept untouched in `E2ETheoremA2.lean`) to any Pool
state `initialState H` reached from a deployment genesis state `deployState` by an arbitrary prior
history of `nPre` validator rounds (`preTxs H`), followed by `nCamp` campaign rounds (`campTxs H`).

Why Finding F-5 occurred in `TheoremABad`:
- `UnauthenticatedRootHistory` and `SameNoteDoubleSpend` quantify over `L : Reached.PathLedger`
  such that `∃ pre, ts H = pre ++ (L.initTx :: L.rest)`, where `L.initTx` is a committed `AS8I`
  (`initialize`) transaction starting from `PreInitClean`.
- Because `theoremA2` evaluated those two events only on the campaign suffix `ts H` starting at an
  already-initialized `initialState` (where `hNatInit` requires tracked native vaults to already be
  Pool-owned), any Pool master initialized before `initialState` had no `AS8I` inside `ts H` and
  was invisible to `UnauthenticatedRootHistory` and `SameNoteDoubleSpend`.

How `theoremA3` resolves Finding F-5:
- Runs the deployment-to-end validator trace `fullTs H := campaignTxLog pool runner deployState
  ((eval H driver).2.map ShaFrame.visible)` over `nPre + nCamp` rounds starting at `deployState`,
  splitting cleanly into:
  - Prior history `preTxs H := campaignTxLog pool runner deployState (preStream H)` reaching
    `initialState H := campaignFinalState pool runner deployState (preStream H)` (carrying any
    pre-existing `AS8I` initializations, deposits, checkpoints, root history, and nullifier markers),
  - Campaign suffix `campTxs H := (fullTs H).drop nPre = campaignTxLog pool runner (initialState H)
    (campStream H)` reaching `after H`.
- Asserts `hNatInit` at the **reachable post-prefix state `initialState H`** (not at `deployState`),
  so `PreInitClean` at `deployState` and `hNatInit` at `initialState H` coexist without conflict.
- Evaluates `UnearnedNativePayout` on `campTxs H` (starting from `initialState H`), and evaluates
  `UnauthenticatedRootHistory`, `DuplicateNullifier`, and `SameNoteDoubleSpend` on the **full
  deployment-to-end trace `fullTs H = preTxs H ++ campTxs H`**. Every pre-existing master initialized
  during `preTxs H` (with its pre-existing root history and nullifier markers) as well as every
  master initialized during `campTxs H` is covered non-vacuously. Setting `nPre = 0` recovers
  `theoremA2` identically.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.TheoremA

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.AsmGlue.Custody
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PoolLedgerRefinement AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G3
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime
open AspisE2E.DriverReplay (project)

attribute [local instance] Classical.propDecidable

/-! ## 1. Prefix/suffix decomposition lemmas for `campaignRun`, `campaignTxLog`, and `receiptCoverage` -/

theorem campaignRun_append (pool : solana_pubkey.Pubkey)
    (runner : CampaignValidatorRunner pool)
    (s0 : PhysicalAccountState) (xs ys : List VisibleCall) :
    campaignRun pool runner s0 (xs ++ ys) =
      let r1 := campaignRun pool runner s0 xs
      let r2 := campaignRun pool runner r1.2 ys
      (r1.1 ++ r2.1, r2.2) := by
  induction xs generalizing s0 with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, campaignRun]
    rw [ih (stepTx pool runner s0 ev).2]

theorem campaignTxLog_append (pool : solana_pubkey.Pubkey)
    (runner : CampaignValidatorRunner pool)
    (s0 : PhysicalAccountState) (xs ys : List VisibleCall) :
    campaignTxLog pool runner s0 (xs ++ ys) =
      campaignTxLog pool runner s0 xs ++
      campaignTxLog pool runner (campaignFinalState pool runner s0 xs) ys := by
  unfold campaignTxLog campaignFinalState
  rw [campaignRun_append]

theorem campaignFinalState_append (pool : solana_pubkey.Pubkey)
    (runner : CampaignValidatorRunner pool)
    (s0 : PhysicalAccountState) (xs ys : List VisibleCall) :
    campaignFinalState pool runner s0 (xs ++ ys) =
      campaignFinalState pool runner (campaignFinalState pool runner s0 xs) ys := by
  unfold campaignFinalState
  rw [campaignRun_append]

theorem campaignTxLog_length (pool : solana_pubkey.Pubkey)
    (runner : CampaignValidatorRunner pool)
    (s0 : PhysicalAccountState) (stream : List VisibleCall) :
    (campaignTxLog pool runner s0 stream).length = stream.length := by
  induction stream generalizing s0 with
  | nil => rfl
  | cons ev rest ih =>
    simp only [campaignTxLog, campaignRun, List.length_cons]
    exact congrArg Nat.succ (ih (stepTx pool runner s0 ev).2)

/-- Splitting a deployment-to-end validator log at round `nPre` yields the exact suffix
generated from the reachable intermediate state `campaignFinalState ... (stream.take nPre)`. -/
theorem campaignTxLog_drop (pool : solana_pubkey.Pubkey)
    (runner : CampaignValidatorRunner pool)
    (deployState : PhysicalAccountState) (stream : List VisibleCall) (nPre : Nat) :
    (campaignTxLog pool runner deployState stream).drop nPre =
      campaignTxLog pool runner
        (campaignFinalState pool runner deployState (stream.take nPre))
        (stream.drop nPre) := by
  conv_lhs => rw [← List.take_append_drop nPre stream]
  rw [campaignTxLog_append]
  by_cases hle : nPre ≤ stream.length
  · have hlen : (campaignTxLog pool runner deployState (stream.take nPre)).length = nPre := by
      rw [campaignTxLog_length, List.length_take, Nat.min_eq_left hle]
    rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (le_of_eq hlen), List.nil_append]
  · have hlt : stream.length < nPre := Nat.lt_of_not_ge hle
    have hdrop : stream.drop nPre = [] := List.drop_eq_nil_of_le (Nat.le_of_lt hlt)
    have htake : stream.take nPre = stream := List.take_of_length_le (Nat.le_of_lt hlt)
    rw [hdrop, htake]
    simp only [campaignTxLog, campaignRun, List.append_nil]
    apply List.drop_eq_nil_of_le
    rw [show (campaignRun pool runner deployState stream).1.length = stream.length from
      campaignTxLog_length pool runner deployState stream]
    exact Nat.le_of_lt hlt

/-- Dropping any prefix of transactions preserves `receiptCoverage` against the full visible stream. -/
theorem receiptCoverage_drop (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13) (stream : List VisibleCall) (nPre : Nat)
    (h : receiptCoverage pool ts stream) :
    receiptCoverage pool (ts.drop nPre) stream := by
  rw [receiptCoverage_iff] at h ⊢
  intro e he
  apply h e
  unfold committedTerminals at he ⊢
  obtain ⟨t, ht, hMem⟩ := List.mem_flatMap.mp he
  exact List.mem_flatMap.mpr ⟨t, List.mem_of_mem_drop ht, hMem⟩

/-! ## 2. Failure events of Theorem A3 (deployment-to-end root history & nullifiers + campaign payouts) -/

/-- Core failure event of Theorem A3 (no Poseidon2 assumption):
- Any unearned or unbound native SOL payout during the campaign suffix `campTxs` (starting from
  the reachable post-prefix state `initialState`), OR
- Any unauthenticated root history on ANY cleanly initialized master on the full deployment-to-end
  history `fullTs = preTxs ++ campTxs` (covering pre-existing masters initialized before
  `initialState` as well as fresh masters initialized during `campTxs`), OR
- Any duplicate nullifier on any master across `fullTs` (forbidding replay of pre-existing
  nullifiers as well as duplicates inside `campTxs`). -/
def TheoremA3BadCore
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (fullTs campTxs : (Bytes → State) → List ObservedTransaction13)
    (natives : List NativeVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  UnearnedNativePayout D d adv kV pool campTxs natives H coins ∨
  UnauthenticatedRootHistory D d ContractAny adv kV dc lc cellBytes1 refBytes
    borrow deref pool token system cellBytes cellLamports fullTs H coins ∨
  DuplicateNullifier pool fullTs H

/-- Full failure event of Theorem A3 ("no unearned payout or same-note double spend from
deployment"): `TheoremA3BadCore` OR two distinct committed spends across `fullTs` consume the
same note commitment on any master initialized during `preTxs` or `campTxs`. -/
def TheoremA3Bad
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (fullTs campTxs : (Bytes → State) → List ObservedTransaction13)
    (natives : List NativeVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  TheoremA3BadCore D d ContractAny adv kV dc lc cellBytes1 refBytes
    borrow deref pool token system cellBytes cellLamports fullTs campTxs natives H coins ∨
  SameNoteDoubleSpend D d ContractAny adv kV dc lc cellBytes1 refBytes
    borrow deref pool token system cellBytes cellLamports fullTs H coins

/-! ## 3. Exact Lean statements of Theorem A3 (every premise explicit) -/

/-- Exact Lean statement of **Theorem A3 Core** (zero Poseidon2 assumption, reachable pre-existing
Pool state reached by `nPre` prior rounds from `deployState`, followed by `nCamp` campaign rounds). -/
def TheoremA3CoreStatement {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (g : Bytes → State) : Prop :=
  let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let fullProject := campaignTxLog pool runner deployState
  let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
  let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
  let campTxs := fun H => visibleTransactions campProject (eval H driver).2
  let initialState := fun H =>
    campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
  let after := fun H =>
    campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  -- Verifier allocator row (adopted R) and positive submission budget.
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  1 ≤ k →
  -- Shared SHA-256 query budget (prior + campaign own + Pool + verifier ≤ Q) and verifier budget (≤ k).
  (∀ H, (eval H driver).1.length ≤ Q) →
  (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
  -- Owner-adopted per-transaction runtime rows across the full deployment-to-end history `fullTs H`.
  (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
    rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
  -- Four Solana runtime boundary rows (ADOPTED 13 Dec 2026; rows 3-4 = trusted toolchain boundary):
  (∀ H, ∀ t ∈ campTxs H, t.1.committed = true →
    PreprocessFeePayerOwnerRow system t.1) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (CpiReturnDataAttributionRow dc lc)) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  -- Native vault preconditions at the REACHABLE post-prefix state `initialState H`
  -- (not at `deployState`, so pre-existing masters initialized in `preTxs H` are allowed).
  (∀ nv ∈ natives, 0 < nv.rentMin) →
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (initialState H nv.vaultKey) ∧
    nv.rentMin ≤ (initialState H nv.vaultKey).copied_lamports.val) →
  -- Conclusions:
  (∀ H, ∀ m : solana_pubkey.Pubkey,
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
    nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ env ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (fun _ infos' _ =>
        (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
        (AspisE2E.ReleaseIds.ReturnedIds →
          AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
          AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
  campaignMass (domV D d adv k) g
    (TheoremA3BadCore D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    BinCombinedMerkleCollision.kappa (Q + k * 1111) ∧
  campaignMass (domV D d adv k) g
    (TheoremA3BadCore D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100

/-- Exact Lean statement of full **Theorem A3** ("no unearned payout or same-note double spend on
any Pool state reachable from deployment", native SOL, adopted Poseidon2 `Poseidon2CR3Bound`). -/
def TheoremA3Statement {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_tot : Nat) (collFound : CampaignSample → Prop)
    (g : Bytes → State) : Prop :=
  let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let fullProject := campaignTxLog pool runner deployState
  let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
  let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
  let campTxs := fun H => visibleTransactions campProject (eval H driver).2
  let initialState := fun H =>
    campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
  let after := fun H =>
    campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  -- Verifier allocator row (adopted R) and positive submission budget.
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  1 ≤ k →
  -- Shared SHA-256 query budget and verifier invocation budget.
  (∀ H, (eval H driver).1.length ≤ Q) →
  (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
  -- Owner-adopted per-transaction runtime rows across `fullTs H`.
  (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
    rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
  -- Four Solana runtime boundary rows (ADOPTED 13 Dec 2026; rows 3-4 = trusted toolchain boundary):
  (∀ H, ∀ t ∈ campTxs H, t.1.committed = true →
    PreprocessFeePayerOwnerRow system t.1) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (CpiReturnDataAttributionRow dc lc)) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  -- Native vault preconditions at the REACHABLE post-prefix state `initialState H`.
  (∀ nv ∈ natives, 0 < nv.rentMin) →
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (initialState H nv.vaultKey) ∧
    nv.rentMin ≤ (initialState H nv.vaultKey).copied_lamports.val) →
  -- Adopted Poseidon2 collision resistance (B1) for same-note double-spend across `fullTs H`.
  Poseidon2CR3Bound (campaignMassPair (domV D d adv k) g) Q_P_tot epsP2Coll collFound →
  (∀ H coins
    (L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system (cellBytes1 ∘ dc) cellLamports H),
    (∃ pre, fullTs H = pre ++ (L.initTx :: L.rest)) →
    SeqPoseidon2Collision (L.events ContractAny borrow deref H)
      (extWOf D d adv k (L.events ContractAny borrow deref) H coins) →
    collFound (H, coins)) →
  -- Conclusions:
  (∀ H, ∀ m : solana_pubkey.Pubkey,
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
    nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ env ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (fun _ infos' _ =>
        (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
        (AspisE2E.ReleaseIds.ReturnedIds →
          AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
          AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
  campaignMass (domV D d adv k) g
    (TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    BinCombinedMerkleCollision.kappa (Q + k * 1111) +
    epsP2Coll Q_P_tot ∧
  campaignMass (domV D d adv k) g
    (TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    epsP2Coll Q_P_tot

/-! ## 4. Proofs of `theoremA3_core`, `theoremA3`, and `theoremA3_decomposed_sha` -/

theorem theoremA3_core {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (g : Bytes → State) :
    TheoremA3CoreStatement dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step nPre nCamp state padding Q k pool token system cellLamports
      rows deployState runner rootEnv natives g := by
  intro ContractReserve hk hSha hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit
  let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let fullProject := campaignTxLog pool runner deployState
  let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
  let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
  let campTxs := fun H => visibleTransactions campProject (eval H driver).2
  let initialState := fun H =>
    campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
  let after := fun H =>
    campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hFullSeq : ∀ H, Transactions13 (fullTs H) deployState (after H) := fun H =>
    campaignTxLog_transactions13 pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hCampSeq : ∀ H, Transactions13 (campTxs H) (initialState H) (after H) := by
    intro H
    have hDrop := campaignTxLog_drop pool runner deployState ((eval H driver).2.map ShaFrame.visible) nPre
    have hAfter : after H = campaignFinalState pool runner (initialState H)
        (((eval H driver).2.map ShaFrame.visible).drop nPre) := by
      dsimp only [after, initialState]
      conv_lhs => rw [← List.take_append_drop nPre ((eval H driver).2.map ShaFrame.visible)]
      exact campaignFinalState_append pool runner deployState _ _
    dsimp only [campTxs, visibleTransactions, campProject]
    rw [hDrop, hAfter]
    exact campaignTxLog_transactions13 pool runner (initialState H)
      (((eval H driver).2.map ShaFrame.visible).drop nPre)
  have hFullCov : ∀ H, receiptCoverage pool (fullTs H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    campaignTxLog_receiptCoverage pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hCampCov : ∀ H, receiptCoverage pool (campTxs H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    receiptCoverage_drop pool (fullTs H) ((eval H driver).2.map ShaFrame.visible) nPre (hFullCov H)
  have hFullSource : ∀ H, ∀ t ∈ fullTs H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun H t ht =>
    concreteTx_of_adopted_and_proposed
      (adoptedTx H t ht)
      (campaignTxLog_committed_thread_and_success pool runner deployState
        ((eval H driver).2.map ShaFrame.visible) t ht)
      (hPoolExec H t ht) (hRetAttr H t ht) (hCopyVis H t ht)
  have hCampSource : ∀ H, ∀ t ∈ campTxs H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun H t ht =>
    hFullSource H t (List.mem_of_mem_drop ht)
  have hCampBal : ∀ H, ∀ nv ∈ natives, ∀ t ∈ campTxs H, t.1.committed = true →
      balanceFootprint system nv.vaultKey t := fun H nv _ t ht hCom =>
    balanceFootprint_of_preprocessFeePayerOwnerRow (hFeePayer H t ht hCom) nv
  -- 1. Full deployment-to-end deterministic nullifier uniqueness (covers pre-existing & campaign spends).
  have hFullLink := fun H t ht =>
    concrete_tx (rowsAtOracle rows dc lc H) (concreteTx_at_oracle rows H (hFullSource H t ht))
      (frame_from_coverage select step (nPre + nCamp) state fullProject (hFullCov H) t ht)
  have hFullShared := fun H t ht => (hFullLink H t ht).1
  have hNodup : ∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup :=
    fun H => (rowsAtOracle rows dc lc H).nodup (fullTs H) deployState (after H) (hFullSeq H)
      (fun t ht => (hFullShared H t ht).toNoG2.toNoG4.toDS8 (rowsAtOracle rows dc lc H).systemId)
  -- 2. Campaign native-vault shape & rent preservation from `initialState H` to `after H`.
  obtain ⟨_, hVaults, _, _, _⟩ :=
    theoremA_core dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step (nPre + nCamp) state padding campProject Q k pool token system cellLamports
      rows initialState after natives g
      ContractReserve hk hSha hCalls hCampSeq hCampSource hCampCov hCampBal hNatRent hNatInit
  -- 3. Deterministic verifier program-ID snapshot binding across all committed roots of `fullTs H`.
  have hIds : ∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId)) := by
    intro H t ht hcom r hr env ix accounts sg b a ok body log hEq hProg hTrace ix' infos' ret' hMem hRet
    have hFrame := frame_from_coverage select step (nPre + nCamp) state fullProject (hFullCov H) t ht hcom r hr
    rw [hEq] at hFrame
    have hSnap : SnapshotAccepted dc lc H ix' infos' :=
      source_log_snapshots rows.metas hTrace (hFrame hProg) ix' infos' ret' hMem hRet
    exact ⟨AspisE2E.ReleaseIds.accepted_snapshot hSnap, fun pin => AspisE2E.ReleaseIds.pinned_snapshot pin hSnap⟩
  -- 4. Pointwise inclusion `TheoremA3BadCore → BadExtractV`.
  have hIncl : ∀ H coins,
      TheoremA3BadCore D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives H coins →
      BadExtractV D d adv k H coins := by
    intro H coins hBad
    rcases hBad with hUnearned | hRootHist | hDup
    · exact unearned_native_payout_imp_badExtract dc lc D d ContractAny cellBytes1
        select step (nPre + nCamp) state padding campProject k pool token system cellLamports rows
        initialState after natives H coins (hCalls H) (hCampSeq H) (hCampSource H) (hCampCov H)
        (hCampBal H) (fun nv hnv => (hNatInit nv hnv H).1) hUnearned
    · exact unauthenticated_root_history_imp_badExtract D d ContractAny adv k dc lc
        cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
        fullTs H coins hRootHist
    · obtain ⟨m, hm⟩ := hDup
      exact False.elim (hm (hNodup H m))
  have hMono := campaignMass_mono (domV D d adv k) g hIncl
  exact ⟨hNodup, hVaults, hIds,
    hMono.trans (badExtract_bound_final_of_shared_sha dc lc D d ContractAny ContractReserve
      select step (nPre + nCamp) state padding Q k hk hSha g),
    hMono.trans (badExtract_bound_d4_of_shared_sha dc lc D d ContractAny ContractReserve
      select step (nPre + nCamp) state padding Q k hk hSha g)⟩

/-- **Theorem A3 (`theoremA3`)**: proves `TheoremA3Statement` (full F1 soundness on any Pool state
reachable from deployment by an arbitrary `nPre`-round prior history `preTxs H`, covering
pre-existing masters, their pre-existing root history, and their pre-existing nullifier markers). -/
theorem theoremA3 {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_tot : Nat) (collFound : CampaignSample → Prop)
    (g : Bytes → State) :
    TheoremA3Statement dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step nPre nCamp state padding Q k pool token system cellLamports
      rows deployState runner rootEnv natives Q_P_tot collFound g := by
  intro ContractReserve hk hSha hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis
    hNatRent hNatInit hP2Coll hReduceColl
  let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let fullProject := campaignTxLog pool runner deployState
  let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
  let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
  let campTxs := fun H => visibleTransactions campProject (eval H driver).2
  let initialState := fun H =>
    campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
  let after := fun H =>
    campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  obtain ⟨hNodup, hVaults, hIds, _, _⟩ :=
    theoremA3_core dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step nPre nCamp state padding Q k pool token system cellLamports
      rows deployState runner rootEnv natives g
      ContractReserve hk hSha hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit
  have hCampSeq : ∀ H, Transactions13 (campTxs H) (initialState H) (after H) := by
    intro H
    have hDrop := campaignTxLog_drop pool runner deployState ((eval H driver).2.map ShaFrame.visible) nPre
    have hAfter : after H = campaignFinalState pool runner (initialState H)
        (((eval H driver).2.map ShaFrame.visible).drop nPre) := by
      dsimp only [after, initialState]
      conv_lhs => rw [← List.take_append_drop nPre ((eval H driver).2.map ShaFrame.visible)]
      exact campaignFinalState_append pool runner deployState _ _
    dsimp only [campTxs, visibleTransactions, campProject]
    rw [hDrop, hAfter]
    exact campaignTxLog_transactions13 pool runner (initialState H)
      (((eval H driver).2.map ShaFrame.visible).drop nPre)
  have hCampCov : ∀ H, receiptCoverage pool (campTxs H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    receiptCoverage_drop pool (fullTs H) ((eval H driver).2.map ShaFrame.visible) nPre
      (campaignTxLog_receiptCoverage pool runner deployState ((eval H driver).2.map ShaFrame.visible))
  have hCampSource : ∀ H, ∀ t ∈ campTxs H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun H t ht =>
    concreteTx_of_adopted_and_proposed
      (adoptedTx H t (List.mem_of_mem_drop ht))
      (campaignTxLog_committed_thread_and_success pool runner deployState
        ((eval H driver).2.map ShaFrame.visible) t (List.mem_of_mem_drop ht))
      (hPoolExec H t (List.mem_of_mem_drop ht))
      (hRetAttr H t (List.mem_of_mem_drop ht))
      (hCopyVis H t (List.mem_of_mem_drop ht))
  have hCampBal : ∀ H, ∀ nv ∈ natives, ∀ t ∈ campTxs H, t.1.committed = true →
      balanceFootprint system nv.vaultKey t := fun H nv _ t ht hCom =>
    balanceFootprint_of_preprocessFeePayerOwnerRow (hFeePayer H t ht hCom) nv
  have hIncl : ∀ H coins,
      TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives H coins →
      BadExtractV D d adv k H coins ∨ collFound (H, coins) := by
    intro H coins hBad
    rcases hBad with hCore | hSame
    · left
      rcases hCore with hUnearned | hRootHist | hDup
      · exact unearned_native_payout_imp_badExtract dc lc D d ContractAny cellBytes1
          select step (nPre + nCamp) state padding campProject k pool token system cellLamports rows
          initialState after natives H coins (hCalls H) (hCampSeq H) (hCampSource H) (hCampCov H)
          (hCampBal H) (fun nv hnv => (hNatInit nv hnv H).1) hUnearned
      · exact unauthenticated_root_history_imp_badExtract D d ContractAny adv k dc lc
          cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
          fullTs H coins hRootHist
      · obtain ⟨m, hm⟩ := hDup
        exact False.elim (hm (hNodup H m))
    · by_cases hB : BadExtractV D d adv k H coins
      · exact Or.inl hB
      · right
        obtain ⟨L, hPre, hColl⟩ := same_note_double_spend_imp_p2coll D d ContractAny adv k
          dc lc cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
          fullTs H coins (hNodup H) hB hSame
        exact hReduceColl H coins L hPre hColl
  have hUnion :
      campaignMass (domV D d adv k) g
        (TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
          pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
      campaignMass (domV D d adv k) g (BadExtractV D d adv k) + epsP2Coll Q_P_tot := by
    refine (campaignMass_mono (domV D d adv k) g hIncl).trans ?_
    refine (campaignMass_union_le (domV D d adv k) g
      (BadExtractV D d adv k) (fun H coins => collFound (H, coins))).trans ?_
    exact add_le_add le_rfl hP2Coll.2.2
  have hFinal := badExtract_bound_final_of_shared_sha dc lc D d ContractAny ContractReserve
    select step (nPre + nCamp) state padding Q k hk hSha g
  have hD4 := badExtract_bound_d4_of_shared_sha dc lc D d ContractAny ContractReserve
    select step (nPre + nCamp) state padding Q k hk hSha g
  exact ⟨hNodup, hVaults, hIds, by linarith, by linarith⟩

/-- **Theorem A3 with Decomposed SHA-256 Counts (`theoremA3_decomposed_sha`)**:
Charges direct SHA-256 queries `Q_own` (prior + campaign), Pool instructions `kP` (at most 2
SHA-256 calls each), and verifier invocations `kV` (at most 1,585 SHA-256 calls each) into the
shared counter `Q := Q_own + 2 * kP + 1585 * kV`. -/
theorem theoremA3_decomposed_sha {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q_own kP kV : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_tot : Nat) (collFound : CampaignSample → Prop)
    (g : Bytes → State) :
    let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullProject := campaignTxLog pool runner deployState
    let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
    let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
    let campTxs := fun H => visibleTransactions campProject (eval H driver).2
    let initialState := fun H =>
      campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
    let after := fun H =>
      campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
    let Q := Q_own + 2 * kP + 1585 * kV
    AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
    1 ≤ kV →
    (∀ H,
      let fs := (eval H driver).2
      (fs.map (fun f => f.own.length)).sum ≤ Q_own ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ kP ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV) →
    (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ H, ∀ t ∈ campTxs H, t.1.committed = true →
      PreprocessFeePayerOwnerRow system t.1) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ nv ∈ natives, 0 < nv.rentMin) →
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (initialState H nv.vaultKey) ∧
      nv.rentMin ≤ (initialState H nv.vaultKey).copied_lamports.val) →
    Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound →
    (∀ H coins
      (L : Reached.PathLedger D d adv kV dc lc cellBytes1 pool token system (cellBytes1 ∘ dc) cellLamports H),
      (∃ pre, fullTs H = pre ++ (L.initTx :: L.rest)) →
      SeqPoseidon2Collision (L.events ContractAny borrow deref H)
        (extWOf D d adv kV (L.events ContractAny borrow deref) H coins) →
      collFound (H, coins)) →
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
    campaignMass (domV D d adv kV) g
      (TheoremA3Bad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
      ((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100 +
      BinCombinedMerkleCollision.kappa (Q + kV * 1111) +
      epsP2Coll Q_P_tot ∧
    campaignMass (domV D d adv kV) g
      (TheoremA3Bad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
      ((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100 +
      epsP2Coll Q_P_tot := by
  intro driver contexts adv fullProject campProject fullTs campTxs initialState after Q
    ContractReserve hkV hCaps adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis
    hNatRent hNatInit hP2Coll hReduceColl
  exact theoremA3 dc lc D d ContractAny cellBytes1 refBytes borrow deref
    select step nPre nCamp state padding Q kV pool token system cellLamports
    rows deployState runner rootEnv natives Q_P_tot collFound g
    ContractReserve hkV
    (shared_sha_budget_of_decomposed dc lc select step (nPre + nCamp) state Q_own kP kV hCaps)
    (fun H => (hCaps H).2.2)
    adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit hP2Coll hReduceColl

/-! ## 5. Coverage witness for pre-existing masters initialized before `initialState` (F-5) -/

/-- Any Pool master initialized inside the prior history `preTxs = campaignTxLog ... (stream.take nPre)`
(before `initialState`) appears in `fullTs = campaignTxLog ... stream` with suffix
`restPre ++ campTxs`, covering both its pre-campaign history and all subsequent campaign transactions. -/
theorem theoremA3_preexisting_master_in_fullTs
    (pool : solana_pubkey.Pubkey) (runner : CampaignValidatorRunner pool)
    (deployState : PhysicalAccountState) (stream : List VisibleCall) (nPre : Nat)
    (pre0 : List ObservedTransaction13) (initTx : ObservedTransaction13)
    (restPre : List ObservedTransaction13)
    (hPreInit : campaignTxLog pool runner deployState (stream.take nPre) = pre0 ++ initTx :: restPre) :
    campaignTxLog pool runner deployState stream =
      pre0 ++ initTx :: (restPre ++ (campaignTxLog pool runner deployState stream).drop nPre) := by
  rw [campaignTxLog_drop]
  conv_lhs => rw [← List.take_append_drop nPre stream]
  rw [campaignTxLog_append, hPreInit]
  simp [List.append_assoc]

/-- Concrete coexistence check (F-5): a `deployState` where `vault` is System-owned (zero lamports,
not yet a Pool vault) transitions via a 1-round prior history (`nPre = 1`, creating the Pool-owned
native vault with 5,890,880 lamports) to `initialState` satisfying `NativeVaultShape pool` and
`890880 ≤ copied_lamports`, while the pre-campaign initialization transaction sits strictly inside
`preTxs` (index 0 of `fullTs`, absent from `campTxs`). -/
theorem theoremA3_preexisting_vault_coexistence
    (pool system vault : solana_pubkey.Pubkey)
    (hNe : pool ≠ system)
    (rent : solana_rent.Rent)
    (evInit evCamp : VisibleCall) :
    let deployState : PhysicalAccountState := fun _ =>
      { copied_owner := system
        copied_lamports := 0#u64
        copied_data := alloc.vec.Vec.new U8 }
    let createdState : PhysicalAccountState := fun k =>
      if k = vault then
        { copied_owner := pool
          copied_lamports := 5890880#u64
          copied_data := alloc.vec.Vec.new U8 }
      else deployState k
    let runner : CampaignValidatorRunner pool :=
      { metas := fun _ _ => alloc.vec.Vec.new _
        signers := fun _ _ => []
        preprocess := fun st _ => st
        postState := fun _ _ => createdState
        rollbackState := fun st _ => st
        body := fun st _ => .atom st createdState
        nonTerminalCommitted := fun _ _ => true
        extraLog := fun _ _ => [] }
    let stream := [evInit, evCamp]
    let fullTs := campaignTxLog pool runner deployState stream
    let preTxs := campaignTxLog pool runner deployState (stream.take 1)
    let campTxs := fullTs.drop 1
    let initialState := campaignFinalState pool runner deployState (stream.take 1)
    (¬ AspisRefine.NativeSol.NativeVaultShape pool (deployState vault)) ∧
    (evInit.1 = .terminal ⟨processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1,
      pool, Slice.new _, Slice.new _, 0#u64, rent, (), (), []⟩ →
      AspisRefine.NativeSol.NativeVaultShape pool (initialState vault) ∧
      890880 ≤ (initialState vault).copied_lamports.val ∧
      preTxs.length = 1 ∧
      campTxs.length = 1 ∧
      fullTs = preTxs ++ campTxs) := by
  intro deployState createdState runner stream fullTs preTxs campTxs initialState
  refine ⟨?_, ?_⟩
  · intro hShape
    exact hNe hShape.1.symm
  · intro hEv
    have hInitState : initialState = createdState := by
      rcases evInit with ⟨c, ans, own⟩
      dsimp only at hEv
      subst hEv
      have hNotTerm : ¬ hasTerminalMagic (Slice.new U8) := by
        intro h
        change ([] : List U8) = [65#u8, 83#u8, 81#u8, 56#u8] at h
        cases h
      simp [initialState, stream, campaignFinalState, campaignRun, stepTx, hNotTerm,
        Transaction21.after, runner]
    refine ⟨?_, ?_, rfl, rfl, rfl⟩
    · rw [hInitState]
      refine ⟨by simp [createdState], ?_⟩
      simp [createdState]
      rfl
    · rw [hInitState]
      simp [createdState]

#print axioms campaignTxLog_drop
#print axioms receiptCoverage_drop
#print axioms theoremA3_core
#print axioms theoremA3
#print axioms theoremA3_decomposed_sha
#print axioms theoremA3_preexisting_master_in_fullTs
#print axioms theoremA3_preexisting_vault_coexistence

end AspisE2E.TheoremA
