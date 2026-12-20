import E2EHarvestRowsAtOracle
import E2EHarvestConcreteTx
import E2EPortHL5NightEntrypointCount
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


open AspisE2E.PortH AspisE2E.PortH.G4 AspisE2E.PortH.G2 AspisE2E.PortH.L5.Night
open AspisE2E.Assembly.DS
variable {pool token system : solana_pubkey.Pubkey} {cells : PoolCellBytes}
    {lam : PoolCellLamports}
    (r : DoubleSpendRowsE2E pool token system cells lam)


def postStable {R : Type} (log : List (Entry32 R)) : Prop :=
  ∀ ix infos ans, .verifier (.invoke_for_return_data () () ix infos ans) ∈ log →
    realVerifierPost r ix infos = r.verifier ix infos

theorem postStable_source {env : InvocationSyscalls7}
    {infos : Slice solana_account_info.AccountInfo} {data : Slice U8}
    {log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)}
    (run : processTraceAt7S solanaSpec env pool infos data [] = .ok (.Ok (),log)) :
    postStable r log := by
  intro ix acc ans mem
  have vmem : VerifierRecord.invoke_for_return_data () () ix acc ans ∈ verifierProjection32 log :=
    List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  rcases processTraceAt7_projected_delta solanaSpec env pool infos data [] log _ run with
    nil | ⟨i,a,y,called,eq⟩
  · rw [nil] at vmem
    exact (List.not_mem_nil vmem).elim
  rw [eq] at vmem
  change _ ∈ [_] at vmem
  cases List.mem_singleton.mp vmem
  cases ans with
  | Err e => exact False.elim (processTraceAt7S_cpiOk env pool infos data log run _ mem)
  | Ok ret =>
    rw [solanaSpec_boundary _ r.verifierBoundary () ix acc] at called
    obtain ⟨out, h, eq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ called
    have same : out = .Ok ret := (Prod.mk.inj (Result.ok_injective eq)).1
    subst out
    exact reachedPost_success r.verifier h

#print axioms postStable_source

end AspisE2E.PortH.G3
