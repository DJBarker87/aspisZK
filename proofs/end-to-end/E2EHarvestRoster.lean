import E2EHarvestMasterAt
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
abbrev MasterEncoding := Array U8 32#usize
open AspisE2E.F16BoundCorollary.PortS (answer answer_eq answer_ok)

/-- Read from the same first-root position as SourceStart. This
classifier is deliberately independent of the decoder coins. -/
def initID (program : solana_pubkey.Pubkey) (t : ObservedTransaction13) : Option MasterID :=
  if t.1.committed then
    match t.1.instructions with
    | .call ix infos _ _ _ _ _ :: _ =>
      if ix.program_id = program ∧ ix.data.slice.val.take 4 = [65#u8,83#u8,56#u8,73#u8] then
        match answer (Slice.index_usize infos 0#usize) with
        | none => none
        | some info => (answer (solana_pubkey.Pubkey.to_bytes info.key)).map (Prod.mk info.key)
      else none
    | _ => none
  else none

def roster (program : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :=
  ts.filterMap (initID program)

theorem startID {H : Bytes → State} {t : ObservedTransaction13}
    {master : solana_pubkey.Pubkey} {mb : MasterEncoding}
    {row : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}
    (start : SourceStart dc lc H pool token system master mb cellBytes cellLamports row t) :
    initID pool t = some (master,mb) := by
  obtain ⟨a,read,key⟩ := start.hInitMasterKey
  simp only [initID,start.hInitCommitted,ite_true,start.hInitInsts,start.hInitEq,
    start.hInitProg,start.hInitMagic,and_self,read,answer_ok,key,start.hMasterBytes,
    Option.map_some]

theorem roster_at {H : Bytes → State} {t : ObservedTransaction13}
    {master : solana_pubkey.Pubkey} {mb : MasterEncoding}
    {row : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}
    (start : SourceStart dc lc H pool token system master mb cellBytes cellLamports row t)
    (pre tail : List ObservedTransaction13) :
    roster pool (pre ++ t :: tail) = roster pool pre ++ (master,mb) :: roster pool tail := by
  simp only [roster,List.filterMap_append,List.filterMap_cons,startID start]

theorem roster_origin {ts : List ObservedTransaction13} {id : MasterID}
    (mem : id ∈ roster pool ts) :
    ∃ pre t tail, ts = pre ++ t :: tail ∧ t.1.committed = true ∧ initID pool t = some id := by
  obtain ⟨t,inTs,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨pre,tail,rfl⟩ := List.append_of_mem inTs
  refine ⟨pre,t,tail,rfl,?_,hit⟩
  by_contra h
  simp [initID,h] at hit

#print axioms startID
#print axioms roster_at
#print axioms roster_origin
end Reached
end AspisE2E.PortH.G3
