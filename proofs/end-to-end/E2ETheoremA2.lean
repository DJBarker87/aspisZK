import E2ETheoremA
import E2EHarvestCampaignTrace
import E2EHarvestProposedRuntimeRows

/-!
# E2ETheoremA2 — Theorem A2: No Unearned Payout on the Campaign-Generated Validator Trace

Restates Theorem A (`AspisE2E.TheoremA.theoremA_core`, `theoremA`, `theoremA_decomposed_sha`)
on the trace lane's campaign-generated validator log (`E2EHarvestCampaignTrace`) and isolated
proposed Solana runtime boundary rows (`E2EHarvestProposedRuntimeRows`), keeping the original
`theoremA` untouched in `E2ETheoremA.lean`.

Scope (owner decision 13 December 2026):
- Soundness only, native SOL vaults only, unaided attacker (no honest users yet).
- Frozen HVZK release pin (`1b85fbcc301`, pole-free verifier, opaque
  `r1_pool_adapter.pool_program_id` and `r1_pool_adapter.registry_program_id`).
- Duplicate-salt (Faerie Gold) remains in scope of the covered code: an attacker can create fake
  payments that cannot be spent, while Theorem A2 bounds unearned/unbound native SOL payouts,
  unauthenticated root history, duplicate nullifiers, and same-note double spends.

Premises removed by construction relative to Theorem A:
- Free `projectTx`, `before`, `after` replaced by a single oracle-independent `initialState`,
  purely operational `runner : CampaignValidatorRunner pool` (zero `Prop` fields), and
  `rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7`, setting
  `ts H := visibleTransactions (campaignTxLog pool runner initialState) (eval H driver).2` and
  `after H := campaignFinalState pool runner initialState ((eval H driver).2.map ShaFrame.visible)`.
- `hSeq : ∀ H, Transactions13 (ts H) (before H) (after H)` — proved by construction
  (`E2EHarvestCampaignTrace.campaignTxLog_transactions13`).
- `hCov : ∀ H, receiptCoverage pool (ts H) ...` (C6 / G1) — proved by construction
  (`E2EHarvestCampaignTrace.campaignTxLog_receiptCoverage`).
- `Thread21 t.1.instructions t.1.entry t.1.after` and `r.RootSuccess` (half of C1, formerly inside
  `ConcreteTx`) — proved by construction
  (`E2EHarvestCampaignTrace.campaignTxLog_committed_thread_and_success`).

Open Solana runtime boundary premises replaced by EXACTLY the four minimal proposed rows
(`E2EHarvestProposedRuntimeRows`, **ADOPTED BY OWNER 13 Dec 2026; rows 3-4 are the trusted toolchain boundary**), separated from
all owner-adopted rows (`AdoptedTxRows`):
- `balanceFootprint` → `hFeePayer : PreprocessFeePayerOwnerRow`
  (via `balanceFootprint_of_preprocessFeePayerOwnerRow`).
- `hProc` (remaining half of C1) → `hPoolExec : AgaveExecutesPoolEntrypointRow`
  (via `concreteTx_of_adopted_and_proposed`).
- `ReplyCell` (C7) → `hRetAttr : OnReplies log (CpiReturnDataAttributionRow dc lc)`
  (via `replyCell_of_cpiReturnDataAttributionRow` / `concreteTx_of_adopted_and_proposed`).
- `TerminalCreationCopyVisible` (C5 / G5 terminal half) →
  `hCopyVis : SignedCopyCpiReadbackRow32`
  (via `terminalCreationCopyVisible_of_signedCopyCpiReadbackRow32` /
  `concreteTx_of_adopted_and_proposed`).

As in Theorem A, `runtimeLogReturns`, `poolChunksM31_12`, `NoteCommitmentZeroPreimageBound` (B2),
and the `attemptPeak` quadratic room condition are not required.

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

/-! ## 1. Exact Lean statements of Theorem A2 (every premise explicit) -/

/-- Exact Lean statement of **Theorem A2 Core** (zero Poseidon2 assumption, trace-constructed
validator log, four explicit proposed Solana runtime rows). -/
def TheoremA2CoreStatement {S : Type}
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
    (n : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (initialState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (g : Bytes → State) : Prop :=
  let driver := canonicalShaCampaign dc lc select step n state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let projectTx := campaignTxLog pool runner initialState
  let ts := fun H => visibleTransactions projectTx (eval H driver).2
  let after := fun H => campaignFinalState pool runner initialState ((eval H driver).2.map ShaFrame.visible)
  -- Verifier allocator row (adopted R) and positive submission budget.
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  1 ≤ k →
  -- Shared SHA-256 query budget (own + Pool + verifier ≤ Q) and verifier invocation budget (≤ k).
  (∀ H, (eval H driver).1.length ≤ Q) →
  (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
  -- Owner-adopted per-transaction and per-root runtime rows (no Thread21, no RootSuccess,
  -- no receiptCoverage, and none of the four proposed runtime rows).
  (∀ H, ∀ t ∈ ts H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
    rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
  -- Four minimal Solana runtime boundary rows (ADOPTED 13 Dec 2026; rows 3-4 = trusted toolchain boundary):
  (∀ H, ∀ t ∈ ts H, t.1.committed = true →
    PreprocessFeePayerOwnerRow system t.1) →
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (CpiReturnDataAttributionRow dc lc)) →
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  -- Initial native vault preconditions at oracle-independent `initialState`.
  (∀ nv ∈ natives, 0 < nv.rentMin) →
  (∀ nv ∈ natives, AspisRefine.NativeSol.NativeVaultShape pool (initialState nv.vaultKey) ∧
    nv.rentMin ≤ (initialState nv.vaultKey).copied_lamports.val) →
  -- Conclusions:
  (∀ H, ∀ m : solana_pubkey.Pubkey,
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
    nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ env ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (fun _ infos' _ =>
        (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
        (AspisE2E.ReleaseIds.ReturnedIds →
          AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
          AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
  campaignMass (domV D d adv k) g
    (TheoremABadCore D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    BinCombinedMerkleCollision.kappa (Q + k * 1111) ∧
  campaignMass (domV D d adv k) g
    (TheoremABadCore D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100

/-- Exact Lean statement of full **Theorem A2** ("no unearned payout or same-note double spend",
native SOL, attacker only, trace-constructed validator log, four explicit proposed Solana runtime
rows, adopted Poseidon2 `Poseidon2CR3Bound` `epsP2Coll Q_P_tot`). -/
def TheoremA2Statement {S : Type}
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
    (n : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (initialState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_tot : Nat) (collFound : CampaignSample → Prop)
    (g : Bytes → State) : Prop :=
  let driver := canonicalShaCampaign dc lc select step n state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let projectTx := campaignTxLog pool runner initialState
  let ts := fun H => visibleTransactions projectTx (eval H driver).2
  let after := fun H => campaignFinalState pool runner initialState ((eval H driver).2.map ShaFrame.visible)
  -- Verifier allocator row (adopted R) and positive submission budget.
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  1 ≤ k →
  -- Shared SHA-256 query budget (own + Pool + verifier ≤ Q) and verifier invocation budget (≤ k).
  (∀ H, (eval H driver).1.length ≤ Q) →
  (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
  -- Owner-adopted per-transaction and per-root runtime rows (no Thread21, no RootSuccess,
  -- no receiptCoverage, and none of the four proposed runtime rows).
  (∀ H, ∀ t ∈ ts H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
    rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
  -- Four minimal Solana runtime boundary rows (ADOPTED 13 Dec 2026; rows 3-4 = trusted toolchain boundary):
  (∀ H, ∀ t ∈ ts H, t.1.committed = true →
    PreprocessFeePayerOwnerRow system t.1) →
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (CpiReturnDataAttributionRow dc lc)) →
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  -- Initial native vault preconditions at oracle-independent `initialState`.
  (∀ nv ∈ natives, 0 < nv.rentMin) →
  (∀ nv ∈ natives, AspisRefine.NativeSol.NativeVaultShape pool (initialState nv.vaultKey) ∧
    nv.rentMin ≤ (initialState nv.vaultKey).copied_lamports.val) →
  -- Adopted Poseidon2 collision resistance (B1) for same-note double-spend across distinct `(sk, salt)`.
  Poseidon2CR3Bound (campaignMassPair (domV D d adv k) g) Q_P_tot epsP2Coll collFound →
  (∀ H coins
    (L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system (cellBytes1 ∘ dc) cellLamports H),
    (∃ pre, ts H = pre ++ (L.initTx :: L.rest)) →
    SeqPoseidon2Collision (L.events ContractAny borrow deref H)
      (extWOf D d adv k (L.events ContractAny borrow deref) H coins) →
    collFound (H, coins)) →
  -- Conclusions:
  (∀ H, ∀ m : solana_pubkey.Pubkey,
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
    nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
  (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ env ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (fun _ infos' _ =>
        (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
        (AspisE2E.ReleaseIds.ReturnedIds →
          AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
          AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
  campaignMass (domV D d adv k) g
    (TheoremABad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    BinCombinedMerkleCollision.kappa (Q + k * 1111) +
    epsP2Coll Q_P_tot ∧
  campaignMass (domV D d adv k) g
    (TheoremABad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    epsP2Coll Q_P_tot

/-! ## 2. Proofs of `theoremA2_core`, `theoremA2`, and `theoremA2_decomposed_sha` -/

/-- **Theorem A2 Core (`theoremA2_core`)**: proves `TheoremA2CoreStatement` (zero Poseidon2
assumption, zero `runtimeLogReturns`, zero `hChunks`, with `Transactions13`, `receiptCoverage`,
`Thread21`, and `RootSuccess` proved by construction from `campaignTxLog`, and with
`balanceFootprint`, `hProc`, `ReplyCell`, and `TerminalCreationCopyVisible` replaced by the
four explicit proposed Solana runtime rows). -/
theorem theoremA2_core {S : Type}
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
    (n : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (initialState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (g : Bytes → State) :
    TheoremA2CoreStatement dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step n state padding Q k pool token system cellLamports
      rows initialState runner rootEnv natives g := by
  intro ContractReserve hk hSha hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit
  let driver := canonicalShaCampaign dc lc select step n state []
  let projectTx := campaignTxLog pool runner initialState
  let ts := fun H => visibleTransactions projectTx (eval H driver).2
  let before := fun (_ : Bytes → State) => initialState
  let after := fun H => campaignFinalState pool runner initialState ((eval H driver).2.map ShaFrame.visible)
  have hSeq : ∀ H, Transactions13 (ts H) (before H) (after H) := fun H =>
    campaignTxLog_transactions13 pool runner initialState ((eval H driver).2.map ShaFrame.visible)
  have hCov : ∀ H, receiptCoverage pool (ts H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    campaignTxLog_receiptCoverage pool runner initialState ((eval H driver).2.map ShaFrame.visible)
  have hSource : ∀ H, ∀ t ∈ ts H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun H t ht =>
    concreteTx_of_adopted_and_proposed
      (adoptedTx H t ht)
      (campaignTxLog_committed_thread_and_success pool runner initialState
        ((eval H driver).2.map ShaFrame.visible) t ht)
      (hPoolExec H t ht) (hRetAttr H t ht) (hCopyVis H t ht)
  have hBal : ∀ H, ∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true →
      balanceFootprint system nv.vaultKey t := fun H nv _ t ht hCom =>
    balanceFootprint_of_preprocessFeePayerOwnerRow (hFeePayer H t ht hCom) nv
  exact theoremA_core dc lc D d ContractAny cellBytes1 refBytes borrow deref
    select step n state padding projectTx Q k pool token system cellLamports
    rows before after natives g
    ContractReserve hk hSha hCalls hSeq hSource hCov hBal hNatRent
    (fun nv hnv _ => hNatInit nv hnv)

/-- **Theorem A2 (`theoremA2`)**: proves `TheoremA2Statement` (full "no unearned payout or
same-note double spend", native SOL, attacker only) on the campaign-generated validator trace.
Discharges `Transactions13`, `receiptCoverage`, `Thread21`, and `RootSuccess` by construction
(`E2EHarvestCampaignTrace`) and reduces `balanceFootprint`, `hProc`, `ReplyCell`, and
`TerminalCreationCopyVisible` to the four minimal proposed Solana runtime rows
(`E2EHarvestProposedRuntimeRows`) plus owner-adopted rows (`AdoptedTxRows`). -/
theorem theoremA2 {S : Type}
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
    (n : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (initialState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_tot : Nat) (collFound : CampaignSample → Prop)
    (g : Bytes → State) :
    TheoremA2Statement dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step n state padding Q k pool token system cellLamports
      rows initialState runner rootEnv natives Q_P_tot collFound g := by
  intro ContractReserve hk hSha hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis
    hNatRent hNatInit hP2Coll hReduceColl
  let driver := canonicalShaCampaign dc lc select step n state []
  let projectTx := campaignTxLog pool runner initialState
  let ts := fun H => visibleTransactions projectTx (eval H driver).2
  let before := fun (_ : Bytes → State) => initialState
  let after := fun H => campaignFinalState pool runner initialState ((eval H driver).2.map ShaFrame.visible)
  have hSeq : ∀ H, Transactions13 (ts H) (before H) (after H) := fun H =>
    campaignTxLog_transactions13 pool runner initialState ((eval H driver).2.map ShaFrame.visible)
  have hCov : ∀ H, receiptCoverage pool (ts H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    campaignTxLog_receiptCoverage pool runner initialState ((eval H driver).2.map ShaFrame.visible)
  have hSource : ∀ H, ∀ t ∈ ts H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun H t ht =>
    concreteTx_of_adopted_and_proposed
      (adoptedTx H t ht)
      (campaignTxLog_committed_thread_and_success pool runner initialState
        ((eval H driver).2.map ShaFrame.visible) t ht)
      (hPoolExec H t ht) (hRetAttr H t ht) (hCopyVis H t ht)
  have hBal : ∀ H, ∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true →
      balanceFootprint system nv.vaultKey t := fun H nv _ t ht hCom =>
    balanceFootprint_of_preprocessFeePayerOwnerRow (hFeePayer H t ht hCom) nv
  exact theoremA dc lc D d ContractAny cellBytes1 refBytes borrow deref
    select step n state padding projectTx Q k pool token system cellLamports
    rows before after natives Q_P_tot collFound g
    ContractReserve hk hSha hCalls hSeq hSource hCov hBal hNatRent
    (fun nv hnv _ => hNatInit nv hnv) hP2Coll hReduceColl

/-- **Theorem A2 with Decomposed SHA-256 Counts (`theoremA2_decomposed_sha`)**:
When an adversary makes at most `Q_own` direct SHA-256 queries, invokes the Pool at most `kP`
times (each charged at most 2 Pool SHA-256 queries for `markerSeed` and `requireDelivery`), and
reaches at most `kV` verifier invocations (each charged at most 1,585 SHA-256 queries), setting
`Q := Q_own + 2 * kP + 1585 * kV` discharges the shared SHA-256 budget and yields full Theorem A2. -/
theorem theoremA2_decomposed_sha {S : Type}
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
    (n : Nat) (state : S) (padding : EntryContext)
    (Q_own kP kV : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (initialState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_tot : Nat) (collFound : CampaignSample → Prop)
    (g : Bytes → State) :
    let driver := canonicalShaCampaign dc lc select step n state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let projectTx := campaignTxLog pool runner initialState
    let ts := fun H => visibleTransactions projectTx (eval H driver).2
    let after := fun H => campaignFinalState pool runner initialState ((eval H driver).2.map ShaFrame.visible)
    let Q := Q_own + 2 * kP + 1585 * kV
    AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
    1 ≤ kV →
    (∀ H,
      let fs := (eval H driver).2
      (fs.map (fun f => f.own.length)).sum ≤ Q_own ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ kP ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV) →
    (∀ H, ∀ t ∈ ts H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ H, ∀ t ∈ ts H, t.1.committed = true →
      PreprocessFeePayerOwnerRow system t.1) →
    (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
    (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ nv ∈ natives, 0 < nv.rentMin) →
    (∀ nv ∈ natives, AspisRefine.NativeSol.NativeVaultShape pool (initialState nv.vaultKey) ∧
      nv.rentMin ≤ (initialState nv.vaultKey).copied_lamports.val) →
    Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound →
    (∀ H coins
      (L : Reached.PathLedger D d adv kV dc lc cellBytes1 pool token system (cellBytes1 ∘ dc) cellLamports H),
      (∃ pre, ts H = pre ++ (L.initTx :: L.rest)) →
      SeqPoseidon2Collision (L.events ContractAny borrow deref H)
        (extWOf D d adv kV (L.events ContractAny borrow deref) H coins) →
      collFound (H, coins)) →
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
    campaignMass (domV D d adv kV) g
      (TheoremABad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
      ((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100 +
      BinCombinedMerkleCollision.kappa (Q + kV * 1111) +
      epsP2Coll Q_P_tot ∧
    campaignMass (domV D d adv kV) g
      (TheoremABad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
      ((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100 +
      epsP2Coll Q_P_tot := by
  intro driver contexts adv projectTx ts after Q
    ContractReserve hkV hCaps adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis
    hNatRent hNatInit hP2Coll hReduceColl
  exact theoremA2 dc lc D d ContractAny cellBytes1 refBytes borrow deref
    select step n state padding Q kV pool token system cellLamports
    rows initialState runner rootEnv natives Q_P_tot collFound g
    ContractReserve hkV
    (shared_sha_budget_of_decomposed dc lc select step n state Q_own kP kV hCaps)
    (fun H => (hCaps H).2.2)
    adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit hP2Coll hReduceColl

#print axioms theoremA2_core
#print axioms theoremA2
#print axioms theoremA2_decomposed_sha

end AspisE2E.TheoremA
