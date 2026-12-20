import E2EHarvestCampaignTrace
import E2EHarvestProposedRuntimeRows
import E2EHarvestConcreteIds
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.G3
open AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.PortH.M2

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisSequenceInvariants.NativeBounds32
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.ExtractionRestated AspisE2E.ExtractionCampaign
open AspisE2E.TerminalAppendRun AspisE2E.TerminalAppend AspisE2E.LaneCodec AspisE2E.AppendDischarge
open AspisE2E.LaneBytesCarried AspisE2E.F16HostParam
open AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PoolLedgerRefinement AspisE2E.AsmGlue AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody
open AspisE2E.Assembly.DS AspisE2E.Assembly AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.Accept
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS
open AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS
open AspisE2E.LeafTreeCore.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS
open AspisSequenceInvariants.PoolSeq4.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Class.PortS AspisE2E.AsmGlue.Custody.PortS AspisE2E.AsmGlue.PortS
open AspisE2E.Assembly.DS.PortS AspisE2E.Assembly.PortS AspisE2E.Close.PortS
open AspisE2E.PoolCostF.PortS

open AspisE2E.PortH.G4 AspisE2E.PortH.G2

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open AspisE2E.PortH.L5
open AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.CampaignTrace
open AspisE2E.PortH.ProposedRuntime

open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.G1.ProjectedDeposits
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.PortH.G1.SharedRecovery AspisE2E.PortH.G1.NoteOwnerCollision
open AspisE2E.HarvestTransport (campaignProgram campaign_search point)
open AspisE2E.HarvestCache (found runP committedRoots)
attribute [local instance] Classical.propDecidable

open AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (project jointDomain winMass reserved_le_lazy driver_budget)

open AspisE2E.PortH.G1
open AspisE2E.Interactive AspisE2E.PortH.G1.ReplyCut
open AspisE2E.PortH.G1.DriverWork AspisE2E.PortH.G1.RootOrder
open AspisE2E.PortH.G1.ZeroRecovery (QueryProgram)
attribute [local irreducible] R0P.poseidonPermutation

open AspisV8R19.OracleFiniteSupport

/-- Track F1 headline theorem on the campaign-generated validator transaction log.

Premises removed by construction (proved in `E2EHarvestCampaignTrace`):
- `pick`, `raw`, `recordTx`, and `receiptCoverage` (C6 / G1);
- free `after` and `hSeq : Transactions13 (ts H) (before H) (after H)`;
- `Thread21 t.1.instructions t.1.entry t.1.after` and `RootSuccess` (half of C1);
- the quadratic width side condition `T ≤ 2 ^ 100 → (T + W) ^ 2 ≤ 2 ^ 140 * T` (T09 / T14),
  discharged from `W ≤ 7844 * T ≤ 8064 * T` under the campaign work budget charging every
  submitted call (`ownCompressions tr.reads + tr.perms.length + n ≤ T`).

Premises reclassified to adopted (`R`, owner decision 13 December 2026):
- `logged : AspisE2E.Adopted20261213.runtimeLogReturns`.

Remaining Solana runtime boundary premises (reduced from `balanceFootprint`, `hProc`,
`ReplyCell`, and `TerminalCreationCopyVisible` in `E2EHarvestProposedRuntimeRows`; explicitly
**ADOPTED BY OWNER 13 Dec 2026; rows 3-4 are the trusted toolchain boundary**):
- `hFeePayer : PreprocessFeePayerOwnerRow`
- `hPoolExec : AgaveExecutesPoolEntrypointRow`
- `hRetAttr : OnReplies log (CpiReturnDataAttributionRow dc lc)`
- `hCopyVis : SignedCopyCpiReadbackRow32` -/
theorem rich_funds_recorded {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (choose : S → ShaHistory → Selection (ShaCall Unit))
    (update : S → (c : ShaCall Unit) → c.Answer → QueryProgram S)
    (n : Nat) (state : S) (padding : EntryContext)
    (T : Nat) (positive : 1 ≤ T)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (initialState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec) :
    let projectTx := campaignTxLog pool runner initialState
    let transactions := visibleTransactions projectTx
    let driver := canonicalShaCampaign dc lc (driverSelector choose) (driverUpdate update) n state []
    let prep := sourcePrep dc lc
    let flow := Rich.nextFlow (Rich.prepare dc lc) (driverSelector choose) (driverUpdate update)
    let initial : S × ShaHistory := (state, [])
    let ticks := List.map (frameTick prep)
    let adv := fun H => Rich.atWorld H (Rich.live flow padding n initial (T + 11 * T))
    let ts := fun H => transactions (eval H driver).2
    let before := fun (_ : Bytes → State) => initialState
    let after := fun H => campaignFinalState pool runner initialState ((eval H driver).2.map ShaFrame.visible)
    ∀
    (work : ∀ H,
      let tr := submitTrace dc lc R0P.poseidonPermutation choose update H n state []
      ownCompressions tr.reads + tr.perms.length + n ≤ T)
    (adoptedTx : ∀ H, ∀ t ∈ ts H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t)
    -- Four minimal Solana runtime boundary rows (ADOPTED 13 Dec 2026; rows 3-4 = trusted toolchain boundary):
    (hFeePayer : ∀ H, ∀ t ∈ ts H, t.1.committed = true →
      PreprocessFeePayerOwnerRow system t.1)
    (hPoolExec : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r)
    (hRetAttr : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc))
    (hCopyVis : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, AspisRefine.NativeSol.NativeVaultShape pool (initialState nv.vaultKey) ∧
      nv.rentMin ≤ (initialState nv.vaultKey).copied_lamports.val)
    (logged : AspisE2E.Adopted20261213.runtimeLogReturns),
    let W := attemptPeak driver transactions pool T
    let p := quotaReport padding D d T T driver ticks transactions pool
    let bad := fun H => rosterBad D d ContractAny (adv H) T dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts before after natives H
    let U := Rich.exposure flow padding n initial D d T T ∪ support (receipt padding D d T driver ticks)
    ∀ g : Bytes → State,
    reportProbability p Report.collides ≤ epsP2Coll (T + W) →
    reportProbability p Report.opens ≤ epsZeroPreimage (T + W) →
    W ≤ 8064 * T ∧
    campaignMass U g bad ≤ (T : ℚ) / 2 ^ 100 ∧
    (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun ix' infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) := by
  intro projectTx transactions driver prep flow initial ticks adv ts before after
    work adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit logged W p bad U g hc hz
  have hRounds : n ≤ T := by
    have h0 := work (fun _ => default)
    omega
  have workOld : ∀ H,
      let tr := submitTrace dc lc R0P.poseidonPermutation choose update H n state []
      ownCompressions tr.reads + tr.perms.length + tr.slots.length ≤ T := by
    intro H
    have hW := work H
    have hSlots := submitTrace_slots_le_rounds dc lc R0P.poseidonPermutation choose update H n state []
    omega
  have hSeq : ∀ H, Transactions13 (ts H) (before H) (after H) := fun H =>
    campaignTxLog_transactions13 pool runner initialState ((eval H driver).2.map ShaFrame.visible)
  have coverage : ∀ H, receiptCoverage pool (ts H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    campaignTxLog_receiptCoverage pool runner initialState ((eval H driver).2.map ShaFrame.visible)
  have source : ∀ H, ∀ t ∈ ts H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := by
    intro H t ht
    exact concreteTx_of_adopted_and_proposed
      (adoptedTx H t ht)
      (campaignTxLog_committed_thread_and_success pool runner initialState
        ((eval H driver).2.map ShaFrame.visible) t ht)
      (hPoolExec H t ht) (hRetAttr H t ht) (hCopyVis H t ht)
  have balance : ∀ H, ∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true →
      balanceFootprint system nv.vaultKey t := fun H nv _ t ht hCom =>
    balanceFootprint_of_preprocessFeePayerOwnerRow (hFeePayer H t ht hCom) nv
  have hWidth : W ≤ 8064 * T :=
    campaignTxLog_attemptPeak_le_8064 dc lc choose update n state pool runner initialState T hRounds
  have room : T ≤ 2 ^ 100 → (T + W) ^ 2 ≤ 2 ^ 140 * T :=
    quadratic_room_of_linear_width hWidth
  have loggedOrig : Labelled.runtimeLogReturns := logged
  refine ⟨hWidth, ?_, ?_⟩
  · exact rich_funds_real_rows dc lc D d ContractAny reserve cellBytes1 refBytes borrow deref
      choose update n state padding projectTx T positive pool token system cellLamports hChunks
      rows before after natives workOld hSeq source coverage balance hNatRent
      (fun nv hnv _ => hNatInit nv hnv) loggedOrig g hc hz room
  · intro H t ht hcom r hr env ix accounts sg b a ok body log hEq hProg hTrace ix' infos' ret' hMem hRet
    have hFrame := frame_from_coverage (driverSelector choose) (driverUpdate update) n state projectTx
      (coverage H) t ht hcom r hr
    rw [hEq] at hFrame
    have hSnap : SnapshotAccepted dc lc H ix' infos' :=
      source_log_snapshots rows.metas hTrace (hFrame hProg) ix' infos' ret' hMem hRet
    exact ⟨AspisE2E.ReleaseIds.accepted_snapshot hSnap, fun pin => AspisE2E.ReleaseIds.pinned_snapshot pin hSnap⟩

#print axioms rich_funds_recorded
end AspisE2E.PortH.G3
