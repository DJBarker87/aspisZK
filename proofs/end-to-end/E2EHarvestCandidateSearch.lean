import E2EHarvestCandidates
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
open AspisE2E.HarvestTransport (campaignProgram path_search point)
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

open AspisE2E.PortH.G3.Reached (PathLedger)
local notation "Ledger" => PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports

open AspisE2E.PortH.G1.WitnessCache
open AspisV8R19.OracleProgramOps (eval_bind)



open AspisE2E.HarvestTransport (pathWideProgram path_wide_transfer path_labels sharedHit labelHit)
open AspisE2E.HarvestCache (finder finder_exact recover_sound valid_eval)
open AspisE2E.PortH.G1.CountedExtraction
attribute [local irreducible] R0P.poseidonPermutation

open AspisE2E.HarvestTransport (pathBareMaster)
namespace Reached
open AspisE2E.HarvestCache (bareSuffix)

open AspisE2E.PortH.G1.ZeroRecovery
open AspisE2E.HarvestCache (billed visit witnessProg every every_cost selected_every bare_suffix_transfer)
open AspisE2E.HarvestTransport (capped capped_total bareBatch pathRepresentative by_event suffix_labels)
attribute [local instance] Classical.propDecidable

theorem candidate_deposit {H : Bytes → State}
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (L : Ledger H) (ts : List ObservedTransaction13)
    (suffix : ∃ pre, ts = pre ++ L.initTx :: L.rest)
    (loc : laneSuffix pool L.masterBytes ts = L.initTx :: L.rest)
    {e : LedgerEvent} {row : NoteRow}
    (ledger : e ∈ L.events contract borrow deref H) (deposit : depositRow e = some row) :
    row ∈ (traceDeposits pool (roster pool ts) ts).filterMap depositRow := by
  let views := (roster pool ts).map (fromTrace pool ts)
  let view := fromTrace pool ts (L.master,L.masterBytes)
  have joins : ∀ v ∈ views, v.ofCampaign ts := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact candidate_join pool ts u
  have member : view ∈ views := List.mem_map.mpr ⟨_,ledger_member L suffix,rfl⟩
  have projected : e ∈ projectTxSeq pool view.master view.masterBytes
      (L.ckTable contract borrow deref H) view.suffix := by
    simp only [view,fromTrace,loc]
    exact ledger
  obtain ⟨i, j, tx, root, txAt, committed, rootAt, origin⟩ :=
    projected_deposit_root pool view.master view.masterBytes _ view.suffix projected deposit
  let pos : Position := (view.offset + i, j)
  have prog := projected_deposit_pool pool view.master view.masterBytes root origin deposit
  have atPos := (indexedRoots_mem pool view.offset view.suffix pos root).mpr
    ⟨i, tx, rfl, txAt, committed, rootAt, prog⟩
  have tagged := (taggedProjection_mem pool view pos e).mpr ⟨root, row, atPos, origin, deposit⟩
  have inProduction := (productionTags_mem pool ts views joins pos e).mpr ⟨view, member, tagged⟩
  exact List.mem_filterMap.mpr ⟨e, List.mem_map.mpr ⟨(pos, e), inProduction, rfl⟩, deposit⟩

def quotaProgram (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (ts : List ObservedTransaction13) (cache : RecoveryCache) :=
  finder (AspisV8R19.OracleProgramOps.bind (visit witnessProg (every cache)) fun _ =>
    bareBatch (fun m => capped (69 * billed pool m ts) (traceMaster pool ids ts m))
      (ids.map Prod.fst).dedup)

theorem quota_cost (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (ts : List ObservedTransaction13) (cache : RecoveryCache) :
    (runP (quotaProgram pool ids ts cache)).1.length ≤
      25 * cache.length + 69 * (committedPoolRoots pool ts).length := by
  have h := (capped_total pool ts (traceMaster pool ids ts) (ids.map Prod.fst)).1
  rw [pool_count_eq] at h
  simp only [runP,quotaProgram,finder_exact,eval_bind,List.length_append]
  exact Nat.add_le_add (every_cost cache) h

#print axioms quota_cost
#print axioms candidate_deposit
end Reached
end AspisE2E.PortH.G3
