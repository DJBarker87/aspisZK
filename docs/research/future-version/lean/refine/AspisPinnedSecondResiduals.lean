import AspisPinnedSecondClosedSum
import AspisPinnedSecondEncoder07
import AspisPinnedSecondEncoder15
import AspisPinnedSecondEncoder21
import AspisPinnedRecordedDerivedRow
/-! Each second residual is zero on the actual matching data. The closed
sum follows algebraically; no residual equation is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned
open scoped BigOperators
attribute [local irreducible] words proofBytes PinnedOpeningPayloads FinalMessageValues
  PinnedSecondValues word SelectedOpeningData.data ConcreteProjection.secondEncoder
  secondClosedSum AspisFuture.StageD.rhs2Of

theorem pinned_second_encoder_values (j : Fin 22) :
    ConcreteProjection.secondEncoder FinalMessageValues (parentIndex (pinnedQueries j)) =
      PinnedSecondValues j := by
  fin_cases j
  · rw [SecondAggregateInput00]
    exact SecondEncoder00Actual
  · rw [SecondAggregateInput01]
    exact SecondEncoder01Actual
  · rw [SecondAggregateInput02]
    exact SecondEncoder02Actual
  · rw [SecondAggregateInput03]
    exact SecondEncoder03Actual
  · rw [SecondAggregateInput04]
    exact SecondEncoder04Actual
  · rw [SecondAggregateInput05]
    exact SecondEncoder05Actual
  · rw [SecondAggregateInput06]
    exact SecondEncoder06Actual
  · rw [SecondAggregateInput07]
    exact SecondEncoder07Actual
  · rw [SecondAggregateInput08]
    exact SecondEncoder08Actual
  · rw [SecondAggregateInput09]
    exact SecondEncoder09Actual
  · rw [SecondAggregateInput10]
    exact SecondEncoder10Actual
  · rw [SecondAggregateInput11]
    exact SecondEncoder11Actual
  · rw [SecondAggregateInput12]
    exact SecondEncoder12Actual
  · rw [SecondAggregateInput13]
    exact SecondEncoder13Actual
  · rw [SecondAggregateInput14]
    exact SecondEncoder14Actual
  · rw [SecondAggregateInput15]
    exact SecondEncoder15Actual
  · rw [SecondAggregateInput16]
    exact SecondEncoder16Actual
  · rw [SecondAggregateInput17]
    exact SecondEncoder17Actual
  · rw [SecondAggregateInput18]
    exact SecondEncoder18Actual
  · rw [SecondAggregateInput19]
    exact SecondEncoder19Actual
  · rw [SecondAggregateInput20]
    exact SecondEncoder20Actual
  · rw [SecondAggregateInput21]
    exact SecondEncoder21Actual

theorem pinned_payload_second_residuals (view : LiteralOpeningView.View) :
    QueryResidualBridge.residuals
      (SelectedOpeningData.data PinnedOpeningPayloads view.word (words pinnedParsed pinnedQueries).final
        view.functionals view.baseFunctional PinnedGamma PinnedKappa Opening0Point Opening1Point)
      pinnedQueries = fun _ => 0 := by
  funext j
  unfold QueryResidualBridge.residuals
  rw [congrFun (selected_second_values view) j]
  rw [SelectedOpeningData.data_f]
  rw [show PinnedOpeningPayloads.row31 = FinalMessageValues by
    unfold PinnedOpeningPayloads; rfl]
  rw [pinned_second_encoder_values,sub_self]

/-- Model input witness shared by the decision's unchanged reader. -/
theorem pinned_input_second_residuals_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      QueryResidualBridge.residuals i.data pinnedQueries = (fun _ => 0) := by
  dsimp only
  obtain ⟨i,hq,hi,hm,_,_⟩ := pinned_source_input_of_recorded D E H hrecord
  obtain ⟨view,hv,hd⟩ := pinned_matching_read_of_recorded D E H hrecord
  have he : typedRows pinnedParsed pinnedQueries (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40))) = pinnedReadRows D E H := by
    rw [pinned_transcript_messages]
    exact Messages.typedRows_take33 _ _ _
  rw [he,hd] at hm
  have same := (Option.some.inj hm).symm
  refine ⟨i,hq,hi,?_⟩
  rw [same]
  exact pinned_payload_second_residuals view

/-- All second residuals vanish individually; batching holds at any rho. -/
theorem pinned_payload_second_batch (view : LiteralOpeningView.View)
    (rho : AspisV8R15.ExactTowerBase.QM31Exact) :
    ∑ j : Fin 22, (LiteralOpeningView.eK rho)^j.val *
      QueryResidualBridge.residuals
        (SelectedOpeningData.data PinnedOpeningPayloads view.word (words pinnedParsed pinnedQueries).final
          view.functionals view.baseFunctional PinnedGamma PinnedKappa Opening0Point Opening1Point)
        pinnedQueries j = 0 := by
  rw [pinned_payload_second_residuals]
  simp only [mul_zero,Finset.sum_const_zero]

theorem pinned_payload_second_closed_sum (view : LiteralOpeningView.View) :
    let d := SelectedOpeningData.data PinnedOpeningPayloads view.word (words pinnedParsed pinnedQueries).final
      view.functionals view.baseFunctional PinnedGamma PinnedKappa Opening0Point Opening1Point
    secondClosedSum LiteralOpeningView.eK d pinnedQueries PinnedRho = FinalRhs2 := by
  dsimp only
  exact (second_closed_sum_of_zero LiteralOpeningView.eK _ pinnedQueries PinnedRho
    (pinned_payload_second_residuals view)).trans (selected_second_rhs2 view)

/-- Both forms of the second check on the same actual source-input witness. -/
theorem pinned_input_second_closed_sum_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      QueryResidualBridge.residuals i.data pinnedQueries = (fun _ => 0) ∧
      secondClosedSum LiteralOpeningView.eK i.data pinnedQueries
        (SelectedChallengeMap.rhoOf i.rho) = FinalRhs2 := by
  dsimp only
  obtain ⟨i,hq,hi,hzero⟩ := pinned_input_second_residuals_of_recorded D E H hrecord
  obtain ⟨j,_,hj,hrhs⟩ := pinned_input_rhs2_of_recorded D E H hrecord
  have same : j = i := Option.some.inj (hj.symm.trans hi)
  subst j
  refine ⟨i,hq,hi,hzero,?_⟩
  exact (second_closed_sum_of_zero LiteralOpeningView.eK i.data pinnedQueries
    (SelectedChallengeMap.rhoOf i.rho) hzero).trans hrhs

#print axioms pinned_input_second_closed_sum_of_recorded

#print axioms pinned_second_encoder_values
#print axioms pinned_payload_second_residuals
#print axioms pinned_input_second_residuals_of_recorded
#print axioms pinned_payload_second_batch
#print axioms pinned_payload_second_closed_sum
end AspisRefine.PinnedArithmetic
