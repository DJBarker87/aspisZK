import AspisPinnedFirst00Fold
import AspisPinnedFirst01Fold
import AspisPinnedFirst02Fold
import AspisPinnedFirst03Fold
import AspisPinnedFirst04Fold
import AspisPinnedFirst05Fold
import AspisPinnedFirst06Fold
import AspisPinnedFirst07Fold
import AspisPinnedFirst08Fold
import AspisPinnedFirst09Fold
import AspisPinnedFirst10Fold
import AspisPinnedFirst11Fold
import AspisPinnedFirst12Fold
import AspisPinnedFirst13Fold
import AspisPinnedFirst14Fold
import AspisPinnedFirst15Fold
import AspisPinnedFirst16Fold
import AspisPinnedFirst17Fold
import AspisPinnedFirst18Fold
import AspisPinnedFirst19Fold
import AspisPinnedFirst20Fold
import AspisPinnedFirst21Fold
import AspisPairResidualBridge
/-! The first residual batch on the pinned recorded source input. This is
an honest recorded-input model certificate, not emitted acceptance or F1B. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned
open scoped BigOperators
attribute [local irreducible] words proofBytes PinnedOpeningPayloads word PinnedGamma Opening0Point

theorem pinned_first_fold_values (j : Fin 22) :
    FirstFold.foldWord Opening0Point
      (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
        (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
      (pinnedQueries j) = (words pinnedParsed pinnedQueries).final (pinnedQueries j) := by
  fin_cases j
  · exact First00FoldActual
  · exact First01FoldActual
  · exact First02FoldActual
  · exact First03FoldActual
  · exact First04FoldActual
  · exact First05FoldActual
  · exact First06FoldActual
  · exact First07FoldActual
  · exact First08FoldActual
  · exact First09FoldActual
  · exact First10FoldActual
  · exact First11FoldActual
  · exact First12FoldActual
  · exact First13FoldActual
  · exact First14FoldActual
  · exact First15FoldActual
  · exact First16FoldActual
  · exact First17FoldActual
  · exact First18FoldActual
  · exact First19FoldActual
  · exact First20FoldActual
  · exact First21FoldActual

theorem pinned_payload_first_residuals (view : LiteralOpeningView.View)
    (hw : view.word = LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) :
    AspisPairResidual.firstResiduals
      (SelectedOpeningData.data PinnedOpeningPayloads view.word (words pinnedParsed pinnedQueries).final
        view.functionals view.baseFunctional PinnedGamma PinnedKappa Opening0Point Opening1Point)
      pinnedQueries = fun _ => 0 := by
  funext j
  change FirstFold.foldWord Opening0Point (TwoFoldExtraction.batchedWord view.word PinnedGamma)
    (pinnedQueries j) - (words pinnedParsed pinnedQueries).final (pinnedQueries j) = 0
  rw [hw,pinned_first_fold_values,sub_self]

/-- Every first residual vanishes on the very input returned by the unchanged
reader. RecordedAgreement is the only condition on the experiment. -/
theorem pinned_input_first_residuals_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      AspisPairResidual.firstResiduals i.data pinnedQueries = (fun _ => 0) := by
  dsimp only
  obtain ⟨i,hq,hi,hm,_,_⟩ := pinned_source_input_of_recorded D E H hrecord
  obtain ⟨view,hv,hd⟩ := pinned_matching_read_of_recorded D E H hrecord
  have he := pinned_terminal_rows D E H
  rw [he,hd] at hm
  have same := (Option.some.inj hm).symm
  have hwords := Messages.readRows_words D E pinnedPublic proofBytes pinnedParsed H
    pinnedQueries pinned_parse_summed
  have hw := opening_read_word (pinnedReadRows D E H) view (words pinnedParsed pinnedQueries)
    hv hwords.1 hwords.2.1
  refine ⟨i,hq,hi,?_⟩
  rw [same]
  exact pinned_payload_first_residuals view hw

/-- Individual vanishing implies the batched equation at any rho. -/
theorem pinned_input_first_batch_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      (∀ j : Fin 22, AspisPairResidual.firstResiduals i.data pinnedQueries j = 0) ∧
      ∀ rho : AspisV8R15.ExactTowerBase.QM31Exact,
        ∑ j : Fin 22, (LiteralOpeningView.eK rho)^j.val *
          AspisPairResidual.firstResiduals i.data pinnedQueries j = 0 := by
  dsimp only
  obtain ⟨i,hq,hi,hzero⟩ := pinned_input_first_residuals_of_recorded D E H hrecord
  refine ⟨i,hq,hi,?_,?_⟩
  · intro j
    exact congrFun hzero j
  · intro rho
    rw [hzero]
    simp only [mul_zero,Finset.sum_const_zero]

#print axioms pinned_first_fold_values
#print axioms pinned_payload_first_residuals
#print axioms pinned_input_first_residuals_of_recorded
#print axioms pinned_input_first_batch_of_recorded
end AspisRefine.PinnedArithmetic
