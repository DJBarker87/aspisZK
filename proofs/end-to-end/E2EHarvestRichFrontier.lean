import E2EHarvestRichGapLaw
import E2EHarvestRichDiagnosticRisk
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


private theorem retained_sourceLabel
    (V : EntryContext → Program Bytes State Bool)
    (adv : Labelled.Driver Bytes State EntryContext FeedbackSymbol)
    (H : Bytes → State) (n : Nat) (h : Labelled.History Bytes State EntryContext FeedbackSymbol)
    (r : Labelled.Record Bytes State EntryContext FeedbackSymbol)
    (member : r ∈ (eval H (Labelled.simulate V Labelled.sourceLabel adv n h)).2) :
    r.reply.2 = Labelled.sourceLabel r.context r.log r.reply.1 := by
  induction n generalizing h with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ n ih =>
    simp only [Labelled.simulate, eval_bind, Labelled.eval_modelStep, eval] at member
    rcases List.mem_cons.mp member with first | later
    · subst r
      rfl
    · exact ih _ later



/-- Restrict the very same row that precedes a new acceptance. -/
def finishFork (D : LiteralByteProtocol.Decoder) (d : Input) (B : Nat) (actual : Tape)
    (H : Bytes → State) (model : ModelTape) : Prop :=
  Labelled.diagnosticRisk ∧
  ∃ prior r rest tail,
    model = prior ++ r :: rest ∧
    actual = prior.map Labelled.Record.verdict ++ r.verdict :: tail ∧
    r ∈ model.take (B-1) ∧ Labelled.negativeObservationGap H [r] ∧
    ClaimsBoxOK ∧ VerifierSevenAllocsOK ∧ Labelled.semanticFrontier H r.context r.log ∧
    Labelled.matchedTranscript D d H r.context r.log ∧
    Labelled.matchedRaw H r.context r.log ∧
    Labelled.matchedPreparation H r.context r.log ∧
    Labelled.finalReached H r.context r.log ∧
    Labelled.authReached D H r.context r.log ∧
    Labelled.feedbackConflict D H r.context r.log ∧
    ∃ x ∈ tail, x.reply = true ∧
      ∀ y ∈ model.map Labelled.Record.verdict, ¬ Labelled.sameInputs D d x y

theorem finishFork_iff (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (B : Nat) (actual : Tape) (H G : Bytes → State) (V : Model)
    (a : Labelled.Driver Bytes State EntryContext FeedbackSymbol)
    (replayed : (eval H (Labelled.simulate (paddedModelF callerFilter2 D d) Labelled.sourceLabel a B
      Labelled.History.empty)).2 = (eval G (Labelled.simulate V Labelled.sourceLabel a B Labelled.History.empty)).2)
    (faithful : ∀ x ∈ actual, x.reply = rustVerdict G x.context) :
    let model := (eval G (Labelled.simulate V Labelled.sourceLabel a B Labelled.History.empty)).2
    finishFork D d B actual H model ↔ Labelled.newAcceptance D d B actual H model := by
  intro model
  constructor
  · rintro ⟨_,prior,r,rest,tail,m,t,early,neg,_,_,_,_,_,_,_,_,_,later⟩
    exact ⟨prior,r,rest,tail,m,t,early,neg,later⟩
  rintro ⟨prior,r,rest,tail,m,t,early,neg,later⟩
  have later' := later
  obtain ⟨x,mem,accepted,_⟩ := later'
  have verdict : rustVerdict G x.context = true :=
    (faithful x (by rw [t]; exact List.mem_append_right _ (List.mem_cons_of_mem _ mem))).symm.trans accepted
  have box : ClaimsBoxOK := by
    by_contra h
    exact Bool.noConfusion (verdict.symm.trans (not_claimsBoxOK_verdict_false h x.context G))
  have staticOK : VerifierSevenAllocsOK := by
    by_contra h
    exact Bool.noConfusion (verdict.symm.trans (not_sevenAllocsOK_verdict_false reserve h x.context G))
  have present : r ∈ (eval H (Labelled.simulate (paddedModelF callerFilter2 D d) Labelled.sourceLabel a B
      Labelled.History.empty)).2 := by
    rw [replayed]
    exact List.mem_of_mem_take early
  have honest := Labelled.submission_log_consistent _ _ _ H B Labelled.History.empty
    (by intro q mem; exact False.elim (List.not_mem_nil mem)) r present
  have cover := Labelled.row_reads _ _ H B Labelled.History.empty r present
  have equal := Labelled.prefix_replay D d r.context H r.log honest cover
  have tr := Labelled.matched_of_prefix D d H r.context r.log equal
  have raw := Labelled.raw_of_record D d H r.context r.log honest cover
  have prep := Labelled.preparation_of_agreement D d H r.context r.log tr raw
  have old := neg
  have label := retained_sourceLabel V a G B Labelled.History.empty r (List.mem_of_mem_take early)
  simp only [Labelled.negativeObservationGap,List.mem_singleton,exists_eq_left] at neg
  obtain ⟨negative,bit,late,_,diff,_⟩ := neg
  rw [bit] at label
  have front := Labelled.gap_reaches_finish D d contract box H r.context r.log negative late
    (fun eq => diff (eq.trans label.symm))
  have final := Labelled.gap_reaches_final D d contract H r.context r.log negative late
    (fun eq => diff (eq.trans label.symm)) front raw prep
  have auth := Labelled.auth_of_final D d H r.context r.log late tr final
  have risk := Labelled.diagnostic_risk_of_gap D d contract H r.context r.log honest cover
    negative late (fun eq => diff (eq.trans label.symm)) final
  exact ⟨risk,prior,r,rest,tail,m,t,early,old,box,staticOK,front,tr,raw,prep,final,
    auth,Labelled.feedback_conflict contract D d r.context H r.log honest cover final auth,later⟩

#print axioms finishFork_iff
end Rich
end AspisE2E.Interactive
