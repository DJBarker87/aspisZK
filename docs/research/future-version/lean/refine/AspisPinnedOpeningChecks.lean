import AspisPinnedMatchingRead
import AspisPinnedOpeningBoundaryArithmetic
import AspisPinnedDerivedRow
import AspisPinnedTowerEval

/-! Opening boundaries and the first derived operand on the actual source input.
These do not assert the semantic terminal or either residual check. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned
attribute [local irreducible] PinnedCircle0 PinnedCircle1 GammaSum5Low PinnedC0 PinnedY
  Opening0Coefficients Opening1Coefficients FinalMessageValues PinnedGamma PinnedKappa
  Opening0Point Opening1Point words

section ScalarBoundaries
local instance pinnedWideField : Field AspisWideTower.WideExact := inferInstance
attribute [local irreducible] QuadraticAlgebra.instField ZMod.instField

/-- Both scalar boundary checks depend only on the decoded payloads and
reached challenges; no relation between words or functionals is required. -/
theorem pinned_payload_boundaries (view : LiteralOpeningView.View) :
    AspisOneTx.Boundaries (SelectedOpeningData.data PinnedOpeningPayloads view.word
      (words pinnedParsed pinnedQueries).final view.functionals view.baseFunctional
      PinnedGamma PinnedKappa Opening0Point Opening1Point) := by
  dsimp only [AspisOneTx.Boundaries,SelectedOpeningData.data,PinnedOpeningPayloads,
    OpeningPolynomialView.firstPolynomial,OpeningPolynomialView.secondPolynomial]
  rw [PinnedYFromPayloads]
  constructor
  · rw [wide_polynomial_eval]
    exact OpeningBoundaryJoin.trans (HonestTowerOperations.wide_mul RoundPairing.quarter
      ((OpeningPolynomialView.polynomial Opening0Coefficients).eval Opening0Point)).symm
  · exact FirstOpeningBoundaryJoin.trans (HonestTowerOperations.wide_mul RoundPairing.quarter
      (JointFunctionalBinding.claimedValue PinnedY PinnedC0 PinnedGamma PinnedKappa)).symm

end ScalarBoundaries

/-- The strict matching read is precisely the data field chosen by input. -/
theorem pinned_input_opening_checks_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      AspisOneTx.Boundaries i.data ∧
      i.data.p1.eval i.data.alpha1 = FinalClaimS ∧
      i.data.f = FinalMessageValues := by
  dsimp only
  obtain ⟨i,hq,hi,hm,_,_⟩ := pinned_source_input_of_recorded D E H hrecord
  obtain ⟨view,hv,hd⟩ := pinned_matching_read_of_recorded D E H hrecord
  have he : typedRows pinnedParsed pinnedQueries (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40))) = pinnedReadRows D E H := by
    rw [pinned_transcript_messages]
    exact Messages.typedRows_take33 _ _ _
  rw [he,hd] at hm
  have same := (Option.some.inj hm).symm
  refine ⟨i,hq,hi,?_,?_,?_⟩
  · rw [same]
    exact pinned_payload_boundaries view
  · rw [same,wide_polynomial_eval]
    exact FinalClaimSFromOpening
  · rw [same]
    rfl

#print axioms pinned_payload_boundaries
#print axioms pinned_input_opening_checks_of_recorded
end AspisRefine.PinnedArithmetic
