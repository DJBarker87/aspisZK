import E2EPortHG1MorningLabelledCoincide

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open FS FS2 AspisRefine AspisRefine.Stage2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW5 AspisBlitzRustFinal AspisBlitzRustBad
open AspisE2E.PortH.G1.ReplyCut

/-- Put the coincident-point case on the original hit trace and put its
collision case on the same collision event used for verdict mismatch. -/
theorem source_containment_at_original_budget_circle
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
      ∃ r ∈ model, rustVerdict H r.context = false ∧ r.reply.1 = false ∧
        earlyFeedback r.context = none ∧
        ∃ address ∈ (eval H (replayFeedbackProgram r.context)).1.map Prod.fst,
          address ∉ r.log.map Prod.fst := by
  rcases source_containment_at_original_budget S sub rejects D X d (circlePointsCoincideCtx d)
    ContractAny ContractReserve converse adv Q B budget H event hit with
    same | collision | ⟨r, member, admitted, accepted, coincide⟩ | gap
  · exact Or.inl same
  · exact Or.inr (Or.inl collision)
  · rcases labelled_coincide_run_covered S sub D X d sourceLabel adv B (Q+11*B) budget H r
        member admitted accepted coincide with collision | charged
    · exact Or.inr (Or.inl ⟨r, member, collision⟩)
    · exact Or.inr (Or.inr (Or.inl charged))
  · exact Or.inr (Or.inr (Or.inr gap))

#print axioms source_containment_at_original_budget_circle
end AspisE2E.PortH.G1.Labelled
