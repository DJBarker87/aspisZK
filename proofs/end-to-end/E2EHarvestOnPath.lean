import E2EHarvestRoster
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


namespace Reached
/-- A master observed in this execution. Other executions need no such account. -/
structure PathLedger (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports) (H : Bytes → State) where
  master : solana_pubkey.Pubkey
  masterBytes : Array U8 32#usize
  initTx : ObservedTransaction13
  rest : List ObservedTransaction13
  before : PhysicalAccountState
  after : PhysicalAccountState
  hF16 : F16SequenceHypsNoG4Z dc lc cellBytes1 H (campaignRunsV D d adv kV H)
    pool token system master masterBytes cellBytes cellLamports
    (initTx) (rest) (before) (after)



def PathLedger.ckTable {D : LiteralByteProtocol.Decoder} {d : Input}
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {H : Bytes → State} (L : PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports H)
    (_ : Bytes → State) : Nat → Nat → List (Fin 8 → List Digest12) :=
  if hGood : ∃ coins, ¬ BadExtractV D d adv kV H coins then
    f16CheckpointTableSZ (oracleSpec dc lc H) ((L.hF16).toF16 ContractAny borrow deref hGood)
  else fun _ _ => []


def PathLedger.events {D : LiteralByteProtocol.Decoder} {d : Input}
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {H : Bytes → State} (L : PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports H)
    (_ : Bytes → State) : List LedgerEvent :=
  projectTxSeq pool L.master L.masterBytes (L.ckTable ContractAny borrow deref H) (L.initTx :: L.rest)

theorem PathLedger.covers {D : LiteralByteProtocol.Decoder} {d : Input}
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {H : Bytes → State} (L : PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports H)
    (coins : GSConcreteByteDecoderBank.RawCoins) (good : ¬ BadExtractV D d adv kV H coins) :
    let es := L.events ContractAny borrow deref
    ∀ (i : Nat) (hi : i < (es H).length) (laneId : Fin 8) (pub : R0P.Public M31),
      (es H)[i]'hi = .terminal laneId pub →
      ∃ w, extWOf D d adv kV es H coins i = some w ∧ SpendRelationCore pub w := by
  let trace := fun G => if G = H then L.initTx :: L.rest else []
  let ck := L.ckTable ContractAny borrow deref
  let view := fun G => projectTxSeq pool L.master L.masterBytes (ck G) (trace G)
  have sub : ∀ G, TerminalRootsSubmitted G pool L.masterBytes (trace G) (campaignRunsV D d adv kV G) := by
    intro G
    by_cases h : G = H
    · subst G
      simpa only [trace, if_pos rfl] using L.hF16.terminalRootsSubmitted
    · simp only [trace, if_neg h, TerminalRootsSubmitted]
      intro t ht
      cases ht
  have valid := spendCovers_of_submitted D d ContractAny adv kV pool L.master L.masterBytes
    ck trace view (fun _ => rfl) sub H coins good
  have eq : view H = L.events ContractAny borrow deref H := by
    simp only [view, ck, trace, if_true, PathLedger.events]
  have ew : extWOf D d adv kV view H coins =
      extWOf D d adv kV (L.events ContractAny borrow deref) H coins := by
    funext i
    unfold extWOf
    rw [eq]
  rw [ew, eq] at valid
  exact valid

#print axioms PathLedger.covers
end Reached
end AspisE2E.PortH.G3
