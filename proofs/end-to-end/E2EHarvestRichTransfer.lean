import E2EPortHG1MorningLabelledPreciseGap
import E2EHarvestRichAcceptance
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

theorem source_containment_new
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
    (H : Oracle) (coins : GSConcreteByteDecoderBank.RawCoins)
    (hit : AspisBlitzRustEmb.rustFails D d ((shadow (paddedModelF S D d) (fun c => encodeFeedback (translatedFeedback H c))
      (fun symbol => decide (symbol = 1)) adv H B History.empty).map Record.verdict) coins) :
    let model := (eval H (simulate (paddedModelF S D d) sourceLabel adv B History.empty)).2
    AspisBlitzRustEmb.rustFails D d (model.map Record.verdict) coins ∨
      prefixCollision SelectedTranscriptParams.params.iv (Q + 11*B + B*1111) model ∨
      R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
        (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
          (embed (paddedModelF S D d) sourceLabel adv (callerImage d)) B [] [])).1 ∨
      newAcceptance D d B
        ((shadow (paddedModelF S D d) (fun c => encodeFeedback (translatedFeedback H c))
          (fun symbol => decide (symbol = 1)) adv H B History.empty).map Record.verdict) H model := by
  rcases new_or_covered D d ContractAny (paddedModelF S D d) adv H B coins hit with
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

#print axioms source_containment_new
end AspisE2E.PortH.G1.Labelled
