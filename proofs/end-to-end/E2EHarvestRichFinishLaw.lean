import E2EHarvestRichFrontier
set_option autoImplicit false
noncomputable section

namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay


open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.PortH.G3
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.NoteOwnerCollision
open Aeneas.Std Aeneas.Std.Result AspisX2


open AspisE2E.DriverReplay (Tape quotaFinish)
open AspisE2E.HarvestCache (pick offered openedZero)
open AspisE2E.CampaignConservation AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound


namespace Rich
open AspisE2E.PortH.G1 AspisBlitzRustAlloc AspisBlitzRustClean AspisBlitzRustConv
open AspisBlitzRustConvW15 (callerFilter2)
open AspisE2E.AsmGlue.Custody (shadow_reply_eq')
attribute [local instance] Classical.propDecidable

open AspisE2E.PortH.G1.ReplyCut
open AspisE2E.DriverReplay (Model)


variable {R S : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (Q B : Nat)
    (driver : Program Bytes State R) (ticks : R → List Tick)

/-- Both traces use the same initially empty memoized oracle. This
comparison is an analysis of the experiment, never a driver input. -/
def finishProbability : ℚ :=
  let a := live flow pad n s (Q+11*B)
  let V := paddedModelF callerFilter2 D d
  let q := Labelled.simulate V Labelled.sourceLabel a B Labelled.History.empty
  lazyMean (compareRuns (receipt pad D d B driver ticks) q) (fun _ => none)
    fun obs => indicator
      (finishFork D d B obs.2.1 (OracleProgramReplay.oracleOf obs.1) obs.2.2)

theorem finish_zero_of_diagnostics (logged : ¬ Labelled.diagnosticRisk) :
    finishProbability flow pad n s D d Q B driver ticks = 0 := by
  unfold finishProbability
  simp only [finishFork,logged,false_and,FS.indicator_false]
  exact FS.lazyMean_const _ _ _

#print axioms finish_zero_of_diagnostics

theorem finish_law (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (aligned : ∀ H, ticks (eval H driver).2 = timeline flow H (source H) n s)
    (cap : ∀ H, ticksCost (ticks (eval H driver).2) ≤ Q+11*B)
    (U : Finset Bytes) (g : Bytes → State)
    (observed : support (receipt pad D d B driver ticks) ⊆ U)
    (model : exposure flow pad n s D d Q B ⊆ U) :
    gapMass flow pad n s D d Q B U g =
      finishProbability flow pad n s D d Q B driver ticks := by
  let a := live flow pad n s (Q+11*B)
  let V := paddedModelF callerFilter2 D d
  let q := Labelled.simulate V Labelled.sourceLabel a B Labelled.History.empty
  have supportQ : support q ⊆ U := fun _ h => model (Finset.mem_union_left _ h)
  have sub := compare_support _ q U observed supportQ
  unfold finishProbability
  dsimp only
  rw [← AspisRefine.Extension.finite_support_extension_law _ U sub g]
  apply mean_congr
  intro h
  let H := AspisRefine.Extension.extendWith U h g
  have exactRun := (receipt_exact flow pad n s D d B (Q+11*B) contract driver ticks H
    (aligned H) (cap H)).1
  have equiv := compare_exact pad D d B driver ticks contract q H
  dsimp only at equiv
  rw [exactRun] at equiv
  have actualEq : (eval H (compareRuns (receipt pad D d B driver ticks) q)).2.1 =
      campaignRunsV D d (atWorld H a) B H := by
    simp only [compareRuns,eval_bind,eval,exactRun]
    exact (point_runs flow pad n s D d B (Q+11*B) contract H).symm
  have replay := OracleProgramReplay.eval_oracleOf H (compareRuns (receipt pad D d B driver ticks) q)
    (eval H (compareRuns (receipt pad D d B driver ticks) q)).1
    (by
      generalize compareRuns (receipt pad D d B driver ticks) q = prog
      induction prog with
      | done result => exact fun _ h => False.elim (List.not_mem_nil h)
      | ask addr next ih =>
        intro query mem
        rcases List.mem_cons.mp mem with first | later
        · subst query
          rfl
        · exact ih (H addr) query later)
    (fun _ mem => mem)
  have replayed := congrArg (fun obs => obs.2.2) replay
  have projectQ (K : Bytes → State) :
      (eval K (compareRuns (receipt pad D d B driver ticks) q)).2.2 = (eval K q).2 := by
    simp only [compareRuns,eval_bind,eval]
  rw [projectQ, projectQ] at replayed
  have fork := finishFork_iff D d contract reserve B (eval H (compareRuns (receipt pad D d B driver ticks) q)).2.1
    (OracleProgramReplay.oracleOf (eval H (compareRuns (receipt pad D d B driver ticks) q)).1) H V a replayed (by
      rw [actualEq]
      intro x mem
      exact shadow_reply_eq' _ _ (atWorld H a) H B [] [] [] x mem)
  have modelEq : (eval H (compareRuns (receipt pad D d B driver ticks) q)).2.2 = (eval H q).2 := by
    simp only [compareRuns, eval_bind, eval]
  rw [modelEq] at equiv
  apply congrArg indicator
  apply propext
  change _ ↔ finishFork D d B _ _ (eval H (compareRuns (receipt pad D d B driver ticks) q)).2.2
  rw [modelEq]
  exact equiv.symm.trans fork.symm

#print axioms finish_law
end Rich
end AspisE2E.Interactive
