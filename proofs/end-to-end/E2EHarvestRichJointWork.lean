import E2EHarvestRichD4
import E2EHarvestJointWork
set_option autoImplicit false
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
/-- One common cap on total work along each history. The two report
bounds are evaluated for the report with both padding limits set to T. -/
theorem rich_funds_joint_work {S : Type}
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
    (projectTx : List VisibleCall → List ObservedTransaction13)
    (T : Nat) (positive : 1 ≤ T)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system (cellBytes1 ∘ dc) cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec) :
    let transactions := visibleTransactions projectTx
    let driver := canonicalShaCampaign dc lc (driverSelector choose) (driverUpdate update) n state []
    let prep := sourcePrep dc lc
    let flow := Rich.nextFlow (Rich.prepare dc lc) (driverSelector choose) (driverUpdate update)
    let initial : S × ShaHistory := (state,[])
    let ticks := List.map (frameTick prep)
    let adv := fun H => Rich.atWorld H (Rich.live flow padding n initial (T + 11*T))
    let ts := fun H => transactions (eval H driver).2
    ∀
    (work : ∀ H,
      let tr := submitTrace dc lc R0P.poseidonPermutation choose update H n state []
      ownCompressions tr.reads + tr.perms.length + tr.slots.length ≤ T)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (source : ∀ H, ∀ t ∈ ts H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost t)
    (coverage : ∀ H, receiptCoverage pool (ts H) ((eval H driver).2.map ShaFrame.visible))
    (balance : ∀ H, ∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true →
      balanceFootprint system nv.vaultKey t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (logged : Labelled.runtimeLogReturns),
    let W := attemptPeak driver transactions pool T
    let p := quotaReport padding D d T T driver ticks transactions pool
    let bad := fun H => rosterBad D d ContractAny (adv H) T dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports ts before after natives H

    let U := Rich.exposure flow padding n initial D d T T ∪ support (receipt padding D d T driver ticks)
    ∀ g : Bytes → State,
    reportProbability p Report.collides ≤ epsP2Coll (T + W) →
    reportProbability p Report.opens ≤ epsZeroPreimage (T + W) →
    (T ≤ 2^100 → (T + W)^2 ≤ 2^140 * T) →
    campaignMass U g bad ≤ (T:ℚ)/2^100 := by
  intro transactions driver prep flow initial ticks adv ts work hSeq source coverage balance
    hNatRent hNatInit logged W p bad U g hc hz room
  let tr := fun H => submitTrace dc lc R0P.poseidonPermutation choose update H n state []
  have each (H) : (tr H).reads.length ≤ T ∧ (tr H).slots.length ≤ T ∧
      (tr H).perms.length ≤ T := by
    have cost : ownCompressions (tr H).reads + (tr H).perms.length +
        (tr H).slots.length ≤ T := work H
    have count := own_reads_le (tr H).reads
    omega
  have raw := (rich_funds_gap dc lc D d ContractAny reserve cellBytes1 refBytes borrow deref
    choose update n state padding projectTx T T positive pool token system cellLamports hChunks
    rows before after natives T (fun H => (each H).1) (fun H => (each H).2.1) hSeq source
    coverage balance hNatRent hNatInit (fun H => (each H).2.2) g hc hz).1
  have zero := Rich.finish_zero_of_diagnostics flow padding n initial D d T T driver ticks
    (Labelled.runtime_log_exact.mp logged)
  change campaignMass U g bad ≤ exactSoundCost (T + 11*T) T + epsP2Coll (T + W) +
    epsZeroPreimage (T + W) + Rich.finishProbability flow padding n initial D d T T driver ticks at raw
  rw [zero, add_zero] at raw
  exact joint_work_budget positive (campaignMass_le_one _ _ _) raw room

#print axioms rich_funds_joint_work
end AspisE2E.PortH.G3
