import E2EHarvestMasterSequence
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

structure SourceIndex (dc : DataCells) (lc : LamportCells)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13) where
  master : solana_pubkey.Pubkey
  masterBytes : Array U8 32#usize
  pos : ∀ H, Fin (ts H).length
  start : ∀ H, SourceStart dc lc H pool token system master masterBytes cellBytes cellLamports
    (rows H) ((ts H).get (pos H))

def indexedLedger
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hShared : ∀ H, ∀ t ∈ ts H, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost t)
    (facts : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      frameFacts cellBytes1 (rows H) r)
    (identify : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions, ∀ env,
      RootCallIdentifiedAt dc lc H (campaignRunsV D d adv kV H) env pool r)
    (i : SourceIndex dc lc pool token system cellBytes cellLamports rows ts) :
    { L : MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows //
      (∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H)) ∧
      L.extW = extWOf D d adv kV (L.toNoG2.toNoG4.events ContractAny borrow deref) } := by
  let first := fun H => (ts H).get (i.pos H)
  let rest := fun H => (ts H).drop ((i.pos H).val + 1)
  have split (H) : ts H = (ts H).take (i.pos H).val ++ first H :: rest H := by
    have h := List.take_append_drop (i.pos H).val (ts H)
    rw [List.drop_eq_getElem_cons (i.pos H).isLt] at h
    exact h.symm
  have seq (H) : Nonempty (F16SequenceHypsNoG3Z dc lc cellBytes1 H (campaignRunsV D d adv kV H)
      pool token system i.master i.masterBytes cellBytes cellLamports (rows H)
      (first H) (rest H) (first H).1.before (after H)) := by
    have whole := hSeq H
    rw [split H] at whole
    have back : ∀ t ∈ first H :: rest H, t ∈ ts H := by
      intro t ht
      rw [split H]
      exact List.mem_append_right _ ht
    exact source_sequence (i.start H) whole (fun t ht => identify H t (back t ht))
      (fun t ht => hShared H t (back t ht)) (fun t ht => facts H t (back t ht))
  let base : MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows :=
    ⟨i.master, i.masterBytes, first, rest, fun H => (first H).1.before, after,
      fun H => Classical.choice (seq H), fun _ _ _ => none⟩
  exact ⟨{base with extW := extWOf D d adv kV (base.toNoG2.toNoG4.events ContractAny borrow deref)}, fun H => ⟨(ts H).take (i.pos H).val, split H⟩, rfl⟩

#print axioms indexedLedger
end AspisE2E.PortH.G3
