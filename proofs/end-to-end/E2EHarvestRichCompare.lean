import E2EHarvestRichReads
import E2EHarvestRichExact
import E2EHarvestRichCampaign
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

private theorem support_bind_subset {I A O P : Type} [DecidableEq I] [Fintype A]
    (p : Program I A O) (next : O → Program I A P) (T : Finset I)
    (hp : support p ⊆ T) (hn : ∀ o, support (next o) ⊆ T) :
    support (AspisV8R19.OracleProgramOps.bind p next) ⊆ T := by
  induction p with
  | done out => exact hn out
  | ask i branch ih =>
    intro q mem
    simp only [AspisV8R19.OracleProgramOps.bind, support, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at mem
    rcases mem with rfl | ⟨a, child⟩
    · exact hp (head_mem _ branch)
    · exact ih a ((child_subset i branch a).trans hp) child

private theorem eval_reads_consistent {I A O : Type} (H : I → A) (p : Program I A O) :
    ∀ query ∈ (eval H p).1, query.2 = H query.1 := by
  induction p with
  | done result => simp only [eval, List.not_mem_nil, false_implies, imp_true_iff]
  | ask address next ih =>
    intro query mem
    rcases List.mem_cons.mp mem with first | later
    · subst query
      rfl
    · exact ih (H address) query later


abbrev ModelTape := List (Labelled.Record Bytes State EntryContext FeedbackSymbol)

def compareRuns {R : Type} (p : Program Bytes State (R × Tape))
    (q : Program Bytes State ModelTape) : Program Bytes State (Tape × ModelTape) :=
  AspisV8R19.OracleProgramOps.bind p fun r =>
    AspisV8R19.OracleProgramOps.bind q fun model => .done (r.2, model)

theorem compare_support {R : Type} (p : Program Bytes State (R × Tape))
    (q : Program Bytes State ModelTape) (U : Finset Bytes)
    (hp : support p ⊆ U) (hq : support q ⊆ U) : support (compareRuns p q) ⊆ U := by
  apply support_bind_subset _ _ _ hp
  intro r
  apply support_bind_subset _ _ _ hq
  intro model
  exact Finset.empty_subset _

variable {R : Type} (pad : EntryContext) (D : LiteralByteProtocol.Decoder) (d : Input)
    (B : Nat) (driver : Program Bytes State R) (ticks : R → List Tick)

theorem compare_exact (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (q : Program Bytes State ModelTape) (H : Bytes → State) :
    let p := receipt pad D d B driver ticks
    let obs := eval H (compareRuns p q)
    Labelled.newAcceptance D d B obs.2.1 (OracleProgramReplay.oracleOf obs.1) obs.2.2 ↔
      Labelled.newAcceptance D d B (eval H p).2.2 H (eval H q).2 := by
  intro p obs
  have shape : obs = ((eval H p).1 ++ (eval H q).1, ( (eval H p).2.2, (eval H q).2)) := by
    simp only [obs,compareRuns,eval_bind,eval,List.append_nil]
  have same : ∀ r : Labelled.Record Bytes State EntryContext FeedbackSymbol,
      r.verdict ∈ (eval H p).2.2 →
      (Labelled.negativeObservationGap (OracleProgramReplay.oracleOf obs.1) [r] ↔
       Labelled.negativeObservationGap H [r]) := by
    intro r mem
    apply negative_local D d contract
    intro address had
    apply OracleProgramReplay.oracleOf_eq H obs.1 (eval_reads_consistent H (compareRuns p q)) address
    rw [shape,List.map_append]
    exact List.mem_append_left _ (receipt_reads pad D d B driver ticks H r.verdict mem address had)
  have left : obs.2.1 = (eval H p).2.2 := by rw [shape]
  have right : obs.2.2 = (eval H q).2 := by rw [shape]
  rw [left,right]
  constructor
  · rintro ⟨prior,r,rest,tail,m,a,early,gap,later⟩
    refine ⟨prior,r,rest,tail,m,a,early,(same r ?_).mp gap,later⟩
    rw [a]
    exact List.mem_append_right _ List.mem_cons_self
  · rintro ⟨prior,r,rest,tail,m,a,early,gap,later⟩
    refine ⟨prior,r,rest,tail,m,a,early,(same r ?_).mpr gap,later⟩
    rw [a]
    exact List.mem_append_right _ List.mem_cons_self

#print axioms compare_exact
end Rich
end AspisE2E.Interactive
