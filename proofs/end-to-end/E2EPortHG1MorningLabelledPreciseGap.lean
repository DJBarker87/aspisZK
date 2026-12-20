import E2EPortHG1MorningLabelledCircleBound
import E2EPortHG1MorningLabelledGap

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std
open FS FS2 AspisRefine AspisRefine.Stage2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW5 AspisBlitzRustFinal AspisBlitzRustBad
open AspisE2E.PortH.G1.ReplyCut

attribute [local irreducible] R0C.V3.hitsChain3

private theorem retained_sourceLabel
    (V : EntryContext → Program Bytes State Bool)
    (adv : Driver Bytes State EntryContext FeedbackSymbol)
    (H : Oracle) (n : Nat) (h : History Bytes State EntryContext FeedbackSymbol)
    (r : Record Bytes State EntryContext FeedbackSymbol)
    (member : r ∈ (eval H (simulate V sourceLabel adv n h)).2) :
    r.reply.2 = sourceLabel r.context r.log r.reply.1 := by
  induction n generalizing h with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ n ih =>
    simp only [simulate, eval_bind, eval_modelStep, eval] at member
    rcases List.mem_cons.mp member with first | later
    · subst r
      rfl
    · exact ih _ later

/-- An actual late fork of two negative symbols with an uncovered
source address and a passed source preflight. -/
def negativeObservationGap (H : Oracle)
    (runs : List (Record Bytes State EntryContext FeedbackSymbol)) : Prop :=
  ∃ r ∈ runs, rustVerdict H r.context = false ∧ r.reply.1 = false ∧
    earlyFeedback r.context = none ∧
    (∃ address ∈ (eval H (replayFeedbackProgram r.context)).1.map Prod.fst,
      address ∉ r.log.map Prod.fst) ∧
    encodeFeedback (translatedFeedback H r.context) ≠ r.reply.2 ∧
    (∃ inputs, callerInputs r.context = .ok (.Ok inputs)) ∧
    (translatedFeedback H r.context = .div ∨ (∃ e, translatedFeedback H r.context = .fail e) ∨
      translatedFeedback (OracleProgramReplay.oracleOf r.log) r.context = .div ∨
      ∃ e, translatedFeedback (OracleProgramReplay.oracleOf r.log) r.context = .fail e)

theorem exact_fork_or_model_event
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (V : EntryContext → Program Bytes State Bool)
    (adv : Driver Bytes State EntryContext FeedbackSymbol)
    (H : Oracle) (n : Nat)
    (event : List (Submission Bytes State EntryContext Bool) → Prop)
    (hit : event ((shadow V (fun c => encodeFeedback (translatedFeedback H c))
      (fun symbol => decide (symbol = 1)) adv H n History.empty).map Record.verdict)) :
    let model := (eval H (simulate V sourceLabel adv n History.empty)).2
    event (model.map Record.verdict) ∨
      (∃ r ∈ model, rustVerdict H r.context ≠ r.reply.1) ∨
      negativeObservationGap H model := by
  dsimp only
  rcases first_fork V sourceLabel (fun c => encodeFeedback (translatedFeedback H c))
    (fun symbol => decide (symbol = 1)) adv H n History.empty with same | ⟨r, member, fork⟩
  · exact Or.inl (same ▸ hit)
  · have actual : decide (encodeFeedback (translatedFeedback H r.context) = 1) =
        rustVerdict H r.context := by
      simpa only [(sourceFeedbackProgram_exact H r.context).1] using
        sourceFeedbackProgram_verdict D d ContractAny H r.context
    rw [actual] at fork
    rcases fork with verdict | ⟨sameBit, differed⟩
    · exact Or.inr (Or.inl ⟨r, member, verdict⟩)
    · have consistent := submission_log_consistent V sourceLabel adv H n History.empty
        (fun _ absent => False.elim (List.not_mem_nil absent)) r member
      have label := retained_sourceLabel V adv H n History.empty r member
      have gap : encodeFeedback (translatedFeedback H r.context) ≠ sourceLabel r.context r.log r.reply.1 :=
        fun equal => differed (equal.trans label.symm)
      obtain ⟨negative, early, address⟩ := sourceLabel_same_verdict_gap D d ContractAny H r.context
        r.log r.reply.1 consistent sameBit gap
      have sourceNegative := sameBit.trans negative
      rw [negative] at gap
      exact Or.inr (Or.inr ⟨r, member, sourceNegative, negative, early, address, differed,
        negative_gap_requires_outer_stop D d ContractAny H r.context r.log sourceNegative gap⟩)

theorem source_containment_at_original_budget_precise
    (S : EntryContext → Bool) (sub : ∀ c, S c = false → callerFilter c = false)
    (rejects : ∀ c, S c = true → ∀ H, rustVerdict H c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (converse : ∀ c H, S c = false → EntryImage c (callerImage d c) →
      ¬ Bad D X c H (callerImage d c) → ¬ circlePointsCoincideCtx d c H →
      Transport.ModelAccepts D H (callerImage d c) → RustAccepts c H (callerImage d c))
    (adv : Driver Bytes State EntryContext FeedbackSymbol)
    (Q B : Nat)
    (budget : ∀ H,
      ownReads (paddedModelF S D d) sourceLabel adv H B History.empty ≤ Q + 11*B)
    (H : Oracle) (event : List (Submission Bytes State EntryContext Bool) → Prop)
    (hit : event ((shadow (paddedModelF S D d) (fun c => encodeFeedback (translatedFeedback H c))
      (fun symbol => decide (symbol = 1)) adv H B History.empty).map Record.verdict)) :
    let model := (eval H (simulate (paddedModelF S D d) sourceLabel adv B History.empty)).2
    event (model.map Record.verdict) ∨
      prefixCollision SelectedTranscriptParams.params.iv (Q + 11*B + B*1111) model ∨
      R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
        (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
          (embed (paddedModelF S D d) sourceLabel adv (callerImage d)) B [] [])).1 ∨
      negativeObservationGap H model := by
  rcases exact_fork_or_model_event D d ContractAny (paddedModelF S D d) adv H B event hit with
    same | ⟨r, member, mismatch⟩ | gap
  · exact Or.inl same
  · rcases labelled_disagreement_covered S sub rejects D X d (circlePointsCoincideCtx d)
      ContractAny ContractReserve converse sourceLabel adv B (Q+11*B) budget H r member mismatch with
      collision | ⟨admitted, accepted, coincide⟩
    · exact Or.inr (Or.inl ⟨r, member, collision⟩)
    · rcases labelled_coincide_run_covered S sub D X d sourceLabel adv B (Q+11*B) budget H r
        member admitted accepted coincide with collision | charged
      · exact Or.inr (Or.inl ⟨r, member, collision⟩)
      · exact Or.inr (Or.inr (Or.inl charged))
  · exact Or.inr (Or.inr (Or.inr gap))

#print axioms source_containment_at_original_budget_precise
end AspisE2E.PortH.G1.Labelled
