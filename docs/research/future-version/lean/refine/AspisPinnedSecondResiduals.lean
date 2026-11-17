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
local instance r40M31Field : Field AspisV8R15.ExactTowerBase.M31Exact := inferInstance
local instance r40CM31Field : Field AspisV8R15.ExactTowerBase.CM31Exact := inferInstance
local instance r40QM31Field : Field AspisV8R15.ExactTowerBase.QM31Exact := inferInstance
local instance r40WideField : Field WideExact := inferInstance
attribute [local irreducible] QuadraticAlgebra.instField ZMod.instField
attribute [local irreducible] words proofBytes PinnedOpeningPayloads FinalMessageValues
  PinnedSecondValues word SelectedOpeningData.data ConcreteProjection.secondEncoder

theorem pinned_second_encoder_values (j : Fin 22) :
    ConcreteProjection.secondEncoder FinalMessageValues (parentIndex (pinnedQueries j)) =
      PinnedSecondValues j := by
  fin_cases j
  · exact SecondEncoder00Actual
  · exact SecondEncoder01Actual
  · exact SecondEncoder02Actual
  · exact SecondEncoder03Actual
  · exact SecondEncoder04Actual
  · exact SecondEncoder05Actual
  · exact SecondEncoder06Actual
  · exact SecondEncoder07Actual
  · exact SecondEncoder08Actual
  · exact SecondEncoder09Actual
  · exact SecondEncoder10Actual
  · exact SecondEncoder11Actual
  · exact SecondEncoder12Actual
  · exact SecondEncoder13Actual
  · exact SecondEncoder14Actual
  · exact SecondEncoder15Actual
  · exact SecondEncoder16Actual
  · exact SecondEncoder17Actual
  · exact SecondEncoder18Actual
  · exact SecondEncoder19Actual
  · exact SecondEncoder20Actual
  · exact SecondEncoder21Actual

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
    ∑ j : Fin 64, d.f j * LiteralOpeningView.eK
      (∑ k : Fin 22, PinnedRho^k.val * QueryResidualBridge.basis pinnedQueries k j) = FinalRhs2 := by
  dsimp only
  have hb := pinned_payload_second_batch view PinnedRho
  rw [QueryResidualBridge.residuals_eq LiteralOpeningView.eK _ _,
    ResidualBatch.weighted_residual_identity] at hb
  have he := (sub_eq_zero.mp hb).symm
  exact he.trans (selected_second_rhs2 view)

/-- Both forms of the second check on the same actual source-input witness. -/
theorem pinned_input_second_closed_sum_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      QueryResidualBridge.residuals i.data pinnedQueries = (fun _ => 0) ∧
      (∑ j : Fin 64, i.data.f j * LiteralOpeningView.eK
        (∑ k : Fin 22, (SelectedChallengeMap.rhoOf i.rho)^k.val *
          QueryResidualBridge.basis pinnedQueries k j)) = FinalRhs2 := by
  dsimp only
  obtain ⟨i,hq,hi,hzero⟩ := pinned_input_second_residuals_of_recorded D E H hrecord
  obtain ⟨j,_,hj,hrhs⟩ := pinned_input_rhs2_of_recorded D E H hrecord
  have same : j = i := Option.some.inj (hj.symm.trans hi)
  subst j
  refine ⟨i,hq,hi,hzero,?_⟩
  have hb : (∑ k : Fin 22, (LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho))^k.val *
      QueryResidualBridge.residuals i.data pinnedQueries k) = 0 := by
    rw [hzero]
    simp only [mul_zero,Finset.sum_const_zero]
  rw [QueryResidualBridge.residuals_eq LiteralOpeningView.eK _ _,
    ResidualBatch.weighted_residual_identity] at hb
  exact (sub_eq_zero.mp hb).symm.trans hrhs

#print axioms pinned_input_second_closed_sum_of_recorded

#print axioms pinned_second_encoder_values
#print axioms pinned_payload_second_residuals
#print axioms pinned_input_second_residuals_of_recorded
#print axioms pinned_payload_second_batch
#print axioms pinned_payload_second_closed_sum
end AspisRefine.PinnedArithmetic
