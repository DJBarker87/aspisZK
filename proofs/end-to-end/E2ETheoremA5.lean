import E2ETheoremA4
import E2EAdoptedRows20261219

/-!
# E2ETheoremA5 — Theorem A5: Theorem A4 with `frameFacts` Discharged and Clean `SourceStartClean`

Addresses `AUDIT-B5.md` §4.1 and `AUDIT-B13.md` §1.4 (items V1 and V2) while leaving `theoremA4`
(`E2ETheoremA4.lean`) untouched.

All unadopted `(v)` items from `AUDIT-B13` §1.4 on `theoremA5` are resolved:
1. `frameFacts` (`E2EHarvestRoots.lean`): **DISCHARGED** via `concrete_tx`.
2. **V1 (`StdBoxArrayFromVec8Preserve Lane12`)**: owner adopted 19 Dec 2026 (`E2EAdoptedRows20261219.lean`),
   replacing the unadopted `SourceStart.boxFromVec` field.
3. **V2 (`SignedCopyOwnerAndAccountReadbackRow32`)**: owner adopted 19 Dec 2026
   (`E2EAdoptedRows20261219.lean`), mirroring `SignedCopyCpiReadbackRow32` for committed Pool
   `AS8I` root calls; directly derives `ProducerReadbackFor IndexedInitCopyRecord` and
   `InitializeCreatedCopyFaithful`, eliminating `SourceStart.hInitBody` (`indexedBodyRows`) as a
   premise.
4. `SourceStartClean` (`E2EAdoptedRows20261219.lean`): retains only the pure deployment-history
   preconditions (`hMasterBytes`, `PreInitClean`, committed `AS8I` root on `master`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.TheoremA

open Classical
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
open AspisE2E.Adopted20261219
open AspisE2E.DriverReplay (project)
open AspisE2E.Bounded

/-! ## 1. Discharging `frameFacts` from `AdoptedTxRows` + Rows 2–4 + `receiptCoverage` -/

/-- **`frameFacts` discharged**: `concrete_tx` (`E2EHarvestConcreteTx.lean:79`) already proves
`frameFacts cellBytes1 (rowsAtOracle rows dc lc H) r` on every committed root of `fullTs H` from
the existing `AdoptedTxRows`, Rows 2–4, and `campaignTxLog_receiptCoverage` premises of `theoremA4`,
so `pathLedger_of_deployed_history` requires NO `frameFacts` hypothesis. -/
theorem pathLedger_of_deployed_history_no_frameFacts {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (k : Nat)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (H : Bytes → State)
    (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13) :
    let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullTs := visibleTransactions (campaignTxLog pool runner deployState) (eval H driver).2
    let rowsH := rowsAtOracle rows dc lc H
    fullTs = pre ++ initTx :: rest →
    ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k →
    (∀ t ∈ fullTs, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ t ∈ fullTs, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
    (∀ t ∈ fullTs, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ t ∈ fullTs, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    SourceStart dc lc H pool token system master masterBytes (cellBytes1 ∘ dc) cellLamports rowsH initTx →
    Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
        (cellBytes1 ∘ dc) cellLamports H //
      L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest } := by
  intro driver contexts adv fullTs rowsH hSplit hCalls adoptedTx hPoolExec hRetAttr hCopyVis hStart
  let fullProject := campaignTxLog pool runner deployState
  have hCov : receiptCoverage pool fullTs ((eval H driver).2.map ShaFrame.visible) :=
    campaignTxLog_receiptCoverage pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hSource : ∀ t ∈ fullTs, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun t ht =>
    concreteTx_of_adopted_and_proposed (adoptedTx t ht)
      (campaignTxLog_committed_thread_and_success pool runner deployState
        ((eval H driver).2.map ShaFrame.visible) t ht)
      (hPoolExec t ht) (hRetAttr t ht) (hCopyVis t ht)
  have hFacts : ∀ t ∈ initTx :: rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
      frameFacts cellBytes1 rowsH r := by
    intro t ht hc r hr
    have hMemFull : t ∈ fullTs := by rw [hSplit]; exact List.mem_append_right _ ht
    exact (concrete_tx rowsH (concreteTx_at_oracle rows H (hSource t hMemFull))
      (frame_from_coverage select step (nPre + nCamp) state fullProject hCov t hMemFull)).2.1 hc r hr
  exact pathLedger_of_deployed_history dc lc D d cellBytes1 select step nPre nCamp state padding k
    pool token system master masterBytes cellLamports rows deployState runner rootEnv natives H
    pre initTx rest hSplit hCalls adoptedTx hPoolExec hRetAttr hCopyVis hStart hFacts

/-! ## 2. Exact Statement and Proof of Theorem A5 -/

/-- Exact Lean statement of **Theorem A5** (Theorem A4 with `frameFacts` discharged, V1
`StdBoxArrayFromVec8Preserve` and V2 `SignedCopyOwnerAndAccountReadbackRow32` owner-adopted on
19 Dec 2026, and clean `SourceStartClean` premise directly deriving `Reached.PathLedger` in the
headline conclusions — zero unadopted `(v)` premises). -/
def TheoremA5Statement {S : Type}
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
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_ext : Nat)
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
  let Q_P_tot := Q_P_ext + f1CollisionAllowance nPre nCamp
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12 →
  1 ≤ nCamp →
  1 ≤ k →
  (∀ H, (eval H driver).1.length ≤ Q) →
  (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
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
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  -- Clean deployment-history premise (`SourceStartClean`; zero `boxFromVec`, zero `hInitBody`):
  -- tracked master `(master, masterBytes)` is cleanly initialized by a committed `AS8I` tx in `fullTs H`.
  (∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧
    Nonempty (SourceStartClean pool master masterBytes initTx)) →
  (∀ nv ∈ natives, 0 < nv.rentMin) →
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (initialState H nv.vaultKey) ∧
    nv.rentMin ≤ (initialState H nv.vaultKey).copied_lamports.val) →
  Bounded.CollisionBound (campaignMassPair (domV D d adv k) g)
    NotePreimage.commit 3 Q_P_ext (f1CollisionAllowance nPre nCamp)
    (f1CollisionStrategy D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp) →
  -- Conclusions:
  -- 1. All Theorem A4 deterministic and probabilistic conclusions:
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
    epsP2Coll Q_P_tot ∧
  -- 2. Derived `Reached.PathLedger` for the tracked deployed master `(master, masterBytes)` at every `H`:
  (∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧
    Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
        (cellBytes1 ∘ dc) cellLamports H //
      L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
  -- 3. Universal derived `Reached.PathLedger` for any master initialized with `SourceStartClean` in `fullTs H`:
  (∀ H (m : solana_pubkey.Pubkey) (mB : Array U8 32#usize)
      (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13),
    fullTs H = pre ++ initTx :: rest →
    SourceStartClean pool m mB initTx →
    Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
        (cellBytes1 ∘ dc) cellLamports H //
      L.master = m ∧ L.masterBytes = mB ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
  campaignMass (domV D d adv k) g
    (TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
    exactSoundCost Q k + epsP2Coll Q_P_tot

/-- **Theorem A5 (`theoremA5`)**: proves `TheoremA5Statement` with V1 (`StdBoxArrayFromVec8Preserve`)
and V2 (`SignedCopyOwnerAndAccountReadbackRow32`) adopted on 19 Dec 2026 and zero unadopted `(v)`
premises. -/
theorem theoremA5 {S : Type}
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
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_ext : Nat)
    (g : Bytes → State) :
    TheoremA5Statement dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step nPre nCamp state padding Q k pool token system master masterBytes cellLamports
      rows deployState runner rootEnv natives Q_P_ext g := by
  intro ContractReserve hBox8 hnCamp1 hk hSha hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis
    hInitCopyVis hInit hNatRent hNatInit hP2Coll
  obtain ⟨hNodup, hVaults, hIds, hExact, hSharp⟩ :=
    theoremA4 dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step nPre nCamp state padding Q k pool token system cellLamports
      rows deployState runner rootEnv natives Q_P_ext g
      ContractReserve hnCamp1 hk hSha hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis
      hNatRent hNatInit hP2Coll
  have hUniv : ∀ H (m : solana_pubkey.Pubkey) (mB : Array U8 32#usize)
      (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13),
      visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2 = pre ++ initTx :: rest →
      SourceStartClean pool m mB initTx →
      Nonempty { L : Reached.PathLedger D d
          (replayAdversary (project (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])
            (receiptContexts (R := Unit) dc lc padding)) padding)
          k dc lc cellBytes1 pool token system (cellBytes1 ∘ dc) cellLamports H //
        L.master = m ∧ L.masterBytes = mB ∧ L.initTx = initTx ∧ L.rest = rest } := by
    intro H m mB pre initTx rest hSplit hStart
    exact pathLedger_of_deployed_history_clean dc lc D d cellBytes1 select step nPre nCamp state padding k
      pool token system m mB cellLamports rows hBox8 deployState runner rootEnv natives H pre initTx rest
      hSplit (hCalls H) (adoptedTx H) (hPoolExec H) (hRetAttr H) (hCopyVis H) (hInitCopyVis H) hStart
  have hTracked : ∀ H, ∃ pre initTx rest,
      visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2 = pre ++ initTx :: rest ∧
      Nonempty { L : Reached.PathLedger D d
          (replayAdversary (project (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])
            (receiptContexts (R := Unit) dc lc padding)) padding)
          k dc lc cellBytes1 pool token system (cellBytes1 ∘ dc) cellLamports H //
        L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest } := by
    intro H
    obtain ⟨pre, initTx, rest, hSplit, ⟨hStart⟩⟩ := hInit H
    exact ⟨pre, initTx, rest, hSplit, hUniv H master masterBytes pre initTx rest hSplit hStart⟩
  refine ⟨hNodup, hVaults, hIds, hExact, hSharp, hTracked, hUniv, ?_⟩
  -- Retain the verifier's unrounded bound on the same event and domain.
  let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
  let adv := replayAdversary (project driver (receiptContexts (R := Unit) dc lc padding)) padding
  let fullTs := fun H => visibleTransactions (campaignTxLog pool runner deployState) (eval H driver).2
  let collision := fun H coins => Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
    (f1CollisionStrategy D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp (H, coins))
  have hIncl := (theoremA4_imp_badExtract_or_boundedWins dc lc D d ContractAny cellBytes1 refBytes
    borrow deref select step nPre nCamp state padding k pool token system cellLamports rows
    deployState runner rootEnv natives hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis
    hNatRent hNatInit).2.2.2
  refine (campaignMass_mono (domV D d adv k) g hIncl).trans ?_
  refine (campaignMass_union_le (domV D d adv k) g (BadExtractV D d adv k) collision).trans ?_
  refine add_le_add ?_ hP2Coll
  rw [campaignMass_eq_rustCampaignMass]
  exact rust_exact_sound D d ContractAny ContractReserve adv k Q
    (replay_adversary_budget_of_shared_counter dc lc select step (nPre + nCamp) state padding Q k hSha) g

/-! ## 2. `PathLedger`-free bad event driven directly by `SourceStart` -/

/-- Root-history failure or same-note double spend on a concrete `(master, masterBytes)` initialized
in `fullTs H = pre ++ initTx :: rest` with `SourceStart`, without an uninstantiated existential
`Reached.PathLedger` quantifier: given any derived `L` for `(initTx, rest)`, either root history
fails or a same-note double spend occurs. -/
def SourceStartMasterBad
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
    (fullTs : (Bytes → State) → List ObservedTransaction13)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13)
    (L : Reached.PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports H) : Prop :=
  fullTs H = pre ++ initTx :: rest ∧
  L.initTx = initTx ∧ L.rest = rest ∧
  ((¬ AllTerminalAnchorsInRootHistory D d ContractAny adv kV dc lc cellBytes1 refBytes
        borrow deref pool token system cellBytes cellLamports H L ∨
    ∃ (pos : Nat) (hPos : pos < (L.events ContractAny borrow deref H).length)
      (laneId : Fin 8) (pub : R0P.Public M31),
      (L.events ContractAny borrow deref H)[pos]'hPos = .terminal laneId pub ∧
      ¬ ∃ w, extWOf D d adv kV (L.events ContractAny borrow deref) H coins pos = some w ∧
          SpendRelationCore pub w) ∨
   ¬ (AspisE2E.UtxoConservation.spentNotesList (L.events ContractAny borrow deref H)
        (extWOf D d adv kV (L.events ContractAny borrow deref) H coins)).Nodup)

/-- Any `SourceStartMasterBad` event on a derived `Reached.PathLedger` lies inside `TheoremA3Bad`. -/
theorem sourceStartMasterBad_imp_theoremA3Bad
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
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13)
    (L : Reached.PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports H)
    (hBad : SourceStartMasterBad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
      pool token system cellBytes cellLamports fullTs H coins pre initTx rest L) :
    TheoremA3Bad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
      pool token system cellBytes cellLamports fullTs campTxs natives H coins := by
  obtain ⟨hSplit, hInitEq, hRestEq, hOr⟩ := hBad
  have hPre : ∃ p, fullTs H = p ++ (L.initTx :: L.rest) := ⟨pre, by rw [hInitEq, hRestEq]; exact hSplit⟩
  rcases hOr with hRoot | hSame
  · exact Or.inl (Or.inr (Or.inl ⟨L, hPre, hRoot⟩))
  · exact Or.inr ⟨L, hPre, hSame⟩

#print axioms pathLedger_of_deployed_history_no_frameFacts
#print axioms theoremA5
#print axioms sourceStartMasterBad_imp_theoremA3Bad

end AspisE2E.TheoremA
