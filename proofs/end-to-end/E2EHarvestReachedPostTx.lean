import E2EHarvestReachedPostFold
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


open AspisE2E.FaithfulVaultEffect AspisE2E.PortH.RuntimeNP
open AspisSequenceInvariants.CarriedBorrow

private theorem poolOnly {R : Type} (calls : List (CallRecord R)) (st : PhysicalAccountState) :
    AspisRefine.Pool.Faithful31.fold r.unsigned r.signed (realVerifierPost r) r.writePost st
      (calls.map Entry.pool) =
    AspisRefine.Pool.Faithful31.fold r.unsigned r.signed r.verifier r.writePost st
      (calls.map Entry.pool) := by
  induction calls generalizing st with
  | nil => rfl
  | cons c cs ih => exact ih (poolEffect r.unsigned r.signed st c)

variable {dc : DataCells} {lc : LamportCells} {natives : List NativeVaultSpec}

theorem concreteRoot_reached {root : Execution21}
    (src : ConcreteRoot dc lc pool cells lam natives r.createExecute r.unsigned r.signed
      r.verifier r.writePost r.lamportPost root) :
    ConcreteRoot dc lc pool cells lam natives r.createExecute r.unsigned r.signed
      (realVerifierPost r) r.writePost r.lamportPost root := by
  cases src with
  | nonPoolRoot ix infos sg b a ok body ne succ ep atom zero gate =>
    exact .nonPoolRoot ix infos sg b a ok body ne succ ep atom zero gate
  | poolRoot env root succ ep zero rent attr copy =>
    refine .poolRoot env root succ ?_ ?_ rent attr ?_
    · cases ep with
      | mk ix infos sg b a ok body eq prog proc faith row eo ed el =>
        refine .mk ix infos sg b a ok body eq prog proc ?_ ?_ eo ed el
        · intro success log run
          unfold Endpoint32
          rw [(postStable_fold r r.unsigned r.signed r.writePost r.lamportPost log _
            (postStable_source r run)).1]
          exact faith success log run
        · intro log run
          exact postStable_writes r _ _ _ _ (postStable_source r run) (row log run)
    · intro ix infos sg b a ok body eq prog log run
      exact (postStable_fold r r.unsigned r.signed r.writePost r.lamportPost log _
        (postStable_source r run)).2.mpr (zero ix infos sg b a ok body eq prog log run)
    · intro ix infos sg b a ok body eq rent rentEq
      intro inputs layout ready plan feePlan n r1 pre initCalls rIn rOut ix' infos' seeds index
        copied account load prepare preEq execute lookup
      rw [poolOnly r]
      exact copy ix infos sg b a ok body eq rent rentEq inputs layout ready plan feePlan n
        r1 pre initCalls rIn rOut ix' infos' seeds index copied account load prepare preEq execute lookup

theorem concreteTx_at_oracle (H : Bytes → State) {t : ObservedTransaction13}
    (src : ConcreteTx dc lc pool system cells lam natives r.createExecute r.unsigned r.signed
      r.verifier r.writePost r.lamportPost t) :
    let rows := rowsAtOracle r dc lc H
    ConcreteTx dc lc pool system cells lam natives rows.createExecute rows.unsigned rows.signed
      rows.verifier rows.writePost rows.lamportPost t := by
  intro rows
  unfold ConcreteTx at *
  split at src <;> rename_i h
  · rw [if_pos h]
    exact ⟨src.1,src.2.1,fun root m => concreteRoot_reached r (src.2.2 root m)⟩
  · rw [if_neg h]
    exact src

#print axioms concreteRoot_reached
#print axioms concreteTx_at_oracle

end AspisE2E.PortH.G3
