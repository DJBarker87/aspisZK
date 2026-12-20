import E2EHarvestMasterSequence
import E2EHarvestAnyMaster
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
variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}

local notation "Ledger" => MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows


/-- A single-world instance. Only the public key and its encoding
are taken from the representative, not the initializer or proof data. -/
structure MasterAt (L : Ledger) (H : Bytes → State) where
  first : ObservedTransaction13
  tail : List ObservedTransaction13
  initial : PhysicalAccountState
  final : PhysicalAccountState
  evidence : F16SequenceHypsNoG3Z dc lc cellBytes1 H (campaignRunsV D d adv kV H)
    pool token system L.master L.masterBytes cellBytes cellLamports (rows H)
    first tail initial final

def actualMaster (L : Ledger) (H : Bytes → State) : MasterAt L H :=
  ⟨L.initTx H, L.rest H, L.before H, L.after H, L.hF16 H⟩

def extendMaster (L : Ledger) (H : Bytes → State) (x : MasterAt L H) : Ledger :=
  let atWorld := Function.update (actualMaster L) H x
  ⟨L.master,L.masterBytes,fun G => (atWorld G).first,fun G => (atWorld G).tail,
    fun G => (atWorld G).initial,fun G => (atWorld G).final,
    fun G => (atWorld G).evidence,fun _ _ _ => none⟩

variable (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)

def worldEvents (L : Ledger) (H : Bytes → State) (x : MasterAt L H) : List LedgerEvent :=
  let table := if good : ∃ coins, ¬ BadExtractV D d adv kV H coins then
    f16CheckpointTableSZ (oracleSpec dc lc H) (x.evidence.toNoG2.toNoG4.toF16 contract borrow deref good)
    else fun _ _ => []
  projectTxSeq pool L.master L.masterBytes table (x.first :: x.tail)

theorem extend_events (L : Ledger) (H : Bytes → State) (x : MasterAt L H) :
    (extendMaster L H x).toNoG2.toNoG4.events contract borrow deref H =
      worldEvents contract borrow deref L H x := by
  change worldEvents contract borrow deref L H (Function.update (actualMaster L) H x H) = _
  rw [Function.update_self]

theorem world_failure (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec) (masters : List Ledger) (H : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins) (L : Ledger) (listed : L ∈ masters)
    (x : MasterAt L H) (suffix : ∃ pre, ts H = pre ++ (x.first :: x.tail))
    (failure : let events := fun _ : Bytes → State => worldEvents contract borrow deref L H x
      utxoConservationBad events (extWOf D d adv kV events) H coins) :
    anyMasterBad D d contract adv kV dc lc cellBytes1 refBytes borrow deref pool token system
      cellBytes cellLamports rows ts before after natives masters H coins := by
  refine .inr ⟨extendMaster L H x,⟨L,listed,rfl⟩,?_,?_⟩
  · change ∃ pre, ts H = pre ++ ((Function.update (actualMaster L) H x H).first ::
        (Function.update (actualMaster L) H x H).tail)
    rw [Function.update_self]
    exact suffix
  · let events := (extendMaster L H x).toNoG2.toNoG4.events contract borrow deref
    have h : events H = worldEvents contract borrow deref L H x :=
      extend_events contract borrow deref L H x
    have same : extWOf D d adv kV events H coins =
        extWOf D d adv kV (fun _ => worldEvents contract borrow deref L H x) H coins := by
      funext i
      unfold extWOf
      rw [h]
    change utxoConservationBad events (extWOf D d adv kV events) H coins
    unfold utxoConservationBad
    rw [same,h]
    exact failure

/-- An initializer on this execution is enough. The transaction rows are
the ones shared by the full campaign. No second all-oracle initializer
function or checkpoint table is needed for the new occurrence. -/
theorem source_occurrence (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec) (masters : List Ledger) (H : Bytes → State)
    (L : Ledger) (listed : L ∈ masters)
    (first : ObservedTransaction13) (pre tail : List ObservedTransaction13)
    (split : ts H = pre ++ first :: tail)
    (start : SourceStart dc lc H pool token system L.master L.masterBytes cellBytes cellLamports
      (rows H) first)
    (seq : Transactions13 (ts H) (before H) (after H))
    (identify : ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env, RootCallIdentifiedAt dc lc H (campaignRunsV D d adv kV H) env pool r)
    (shared : ∀ t ∈ ts H, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost t)
    (facts : ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      frameFacts cellBytes1 (rows H) r) :
    ∃ x : MasterAt L H, x.first = first ∧ x.tail = tail ∧ x.initial = first.1.before ∧
      x.final = after H ∧ ∀ coins,
      (let events := fun _ : Bytes → State => worldEvents contract borrow deref L H x
       utxoConservationBad events (extWOf D d adv kV events) H coins) →
      anyMasterBad D d contract adv kV dc lc cellBytes1 refBytes borrow deref pool token system
        cellBytes cellLamports rows ts before after natives masters H coins := by
  rw [split] at seq
  have back : ∀ t ∈ first :: tail, t ∈ ts H := by
    intro t ht
    rw [split]
    exact List.mem_append_right _ ht
  obtain ⟨evidence⟩ := source_sequence start seq (fun t ht => identify t (back t ht))
    (fun t ht => shared t (back t ht)) (fun t ht => facts t (back t ht))
  let x : MasterAt L H := ⟨first,tail,first.1.before,after H,evidence⟩
  exact ⟨x,rfl,rfl,rfl,rfl,fun coins =>
    world_failure contract borrow deref ts before after natives masters H coins L listed x ⟨pre,split⟩⟩

#print axioms source_occurrence
#print axioms extend_events
#print axioms world_failure
end AspisE2E.PortH.G3
