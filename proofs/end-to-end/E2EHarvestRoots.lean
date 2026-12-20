import E2EHarvestIdentify
import E2EHarvestReportCampaign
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

open AspisE2E.PortH.RuntimeNP AspisE2E.PortH.Night.Sha
variable {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}

def frameFacts (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (r : Execution21) : Prop :=
  (∃ env, PoolRootEntrypointNoG2 (oracleSpec dc lc H) env pool cellBytes cellLamports rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r) →
  ∃ env, PoolRootEntrypointNoG2 (oracleSpec dc lc H) env pool cellBytes cellLamports rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r ∧
    RootCarrierFaithful dc lc cellBytes1 cellBytes H env pool r ∧
    ZRowS (oracleSpec dc lc H) pool rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost env r

theorem frame_root {r : Execution21}
    (identify : ∀ env, RootCallIdentifiedAt dc lc H runs env pool r)
    (shared : RootClassE2ENoG3 (oracleSpec dc lc H) pool cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r)
    (facts : frameFacts cellBytes1 rows r) :
    RootClassF16NoG3 (oracleSpec dc lc H)
      (fun env r' => RootCarrierFaithful dc lc cellBytes1 cellBytes H env pool r' ∧
        RootCallIdentifiedAt dc lc H runs env pool r' ∧
        ZRowS (oracleSpec dc lc H) pool rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost env r')
      pool cellBytes cellLamports rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r := by
  cases shared with
  | poolRoot env _ succ entry _ =>
    obtain ⟨other, ep, carrier, zero⟩ := facts ⟨env, entry⟩
    exact .poolRoot other _ succ ep ⟨carrier, identify _, zero⟩
  | nonPoolRoot ix infos sg b a ok body ne all ep atom zero gate =>
    exact .nonPoolRoot ix infos sg b a ok body ne all ep atom zero gate

theorem frame_tx {t : ObservedTransaction13}
    (identify : t.1.committed = true → ∀ r ∈ t.1.instructions, ∀ env, RootCallIdentifiedAt dc lc H runs env pool r)
    (shared : TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t)
    (facts : t.1.committed = true → ∀ r ∈ t.1.instructions, frameFacts cellBytes1 rows r) :
    TxClassF16NoG3 (oracleSpec dc lc H)
      (fun env r' => RootCarrierFaithful dc lc cellBytes1 cellBytes H env pool r' ∧
        RootCallIdentifiedAt dc lc H runs env pool r' ∧
        ZRowS (oracleSpec dc lc H) pool rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost env r')
      pool system cellBytes cellLamports rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t := by
  cases shared with
  | failed hf row => exact .failed hf row
  | committed hc pre th roots =>
    exact .committed hc pre th (fun r hr => frame_root (identify hc r hr) (roots r hr) (facts hc r hr))

#print axioms frame_root
#print axioms frame_tx
end AspisE2E.PortH.G3
