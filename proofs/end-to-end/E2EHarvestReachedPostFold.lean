import E2EHarvestReachedPostLog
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


variable {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
    (w : WriteDataPostState) (lp : AspisRefine.NativeSol.TransferLamportsPostState)

theorem postStable_step (e : Entry32 R) (st : PhysicalAccountState)
    (h : postStable r [e]) :
    effect32 u s (realVerifierPost r) w lp st e = effect32 u s r.verifier w lp st e ∧
    (ZeroAssignCpiStep32 pool u s (realVerifierPost r) st e ↔
      ZeroAssignCpiStep32 pool u s r.verifier st e) := by
  cases e with
  | verifier c =>
    cases c with
    | invoke_for_return_data x y ix infos ans =>
      cases x
      cases y
      simp only [effect32, ZeroAssignCpiStep32, ZeroAssignCpiStep,
        h ix infos ans (List.mem_singleton.mpr rfl), iff_self, and_self]
  | _ => exact ⟨rfl,Iff.rfl⟩

theorem postStable_fold (log : List (Entry32 R)) (st : PhysicalAccountState)
    (h : postStable r log) :
    fold32 u s (realVerifierPost r) w lp st log = fold32 u s r.verifier w lp st log ∧
    (ZeroAssignCpiLog32 pool u s (realVerifierPost r) w lp st log ↔
      ZeroAssignCpiLog32 pool u s r.verifier w lp st log) := by
  induction log generalizing st with
  | nil => exact ⟨rfl,Iff.rfl⟩
  | cons e rest ih =>
    have first : postStable r [e] := by
      intro ix infos ans hm
      exact h _ _ _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp hm)))
    have tail : postStable r rest := fun i a y m => h i a y (List.mem_cons_of_mem _ m)
    obtain ⟨step,zero⟩ := postStable_step r u s w lp e st first
    simp only [fold32, List.foldl_cons, ZeroAssignCpiLog32, step, zero]
    obtain ⟨f,z⟩ := ih (effect32 u s r.verifier w lp st e) tail
    exact ⟨f, and_congr Iff.rfl z⟩

theorem postStable_writes {log : List (Entry32 R)} {st : PhysicalAccountState}
    {accounts : Slice solana_account_info.AccountInfo}
    (stable : postStable r log)
    (bounds : AspisE2E.Sat3.Writes.WriteOwnAccountBoundsRow u s r.verifier w lp accounts st log) :
    AspisE2E.Sat3.Writes.WriteOwnAccountBoundsRow u s (realVerifierPost r) w lp accounts st log := by
  intro p q i a start stop bytes eq index wrote
  subst log
  have sub : postStable r p := fun x y z m => stable x y z (List.mem_append_left _ m)
  rw [(postStable_fold r u s w lp p st sub).1]
  exact bounds p q i a start stop bytes rfl index wrote

#print axioms postStable_step
#print axioms postStable_fold
#print axioms postStable_writes

end AspisE2E.PortH.G3
