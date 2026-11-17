import AspisPinnedProductRelation
import AspisPinnedProductQueryWeight
import AspisPinnedProductCircles
/-! Final product for the pinned recorded source-input reader. This is a
recorded-input model certificate. FinalPartR33 and ModelAccepts assembly are
out of scope. F1B remains MEASURED, not proved. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase AspisFuture.StageD
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned AspisWeightsModel
attribute [local irreducible] words proofBytes PinnedOpeningPayloads FinalMessageValues
  PinnedKappa Opening0Point Opening1Point PinnedRho word
  foldAll finalClaim AspisAcceptance.relW qweight

theorem product_selected_parameters (payloads : SelectedOpeningData.Payloads)
    (W : Fin 29 → MatchingSupport.InitialWord WideExact)
    (V : MatchingSupport.FinalWord WideExact)
    (F : Fin 6 → MatchingSupport.Functional WideExact)
    (F0 : MatchingSupport.Functional WideExact) (gamma kappa a0 a1 : WideExact) :
    (SelectedOpeningData.data payloads W V F F0 gamma kappa a0 a1).kappa = kappa ∧
    (SelectedOpeningData.data payloads W V F F0 gamma kappa a0 a1).alpha0 = a0 ∧
    (SelectedOpeningData.data payloads W V F F0 gamma kappa a0 a1).alpha1 = a1 := by
  exact ⟨rfl,rfl,rfl⟩

/-- RecordedAgreement is the sole experiment condition. The data are those
returned by the unchanged input reader, with the recorded rounds and claims. -/
theorem pinned_input_final_product_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      AspisAcceptance.FinalCheck LiteralOpeningView.eK FinalRounds FinalClaimS FinalRhs2
        FinalLambda (SelectedChallengeMap.rhoOf i.rho) i.data pinnedQueries := by
  dsimp only
  obtain ⟨i,hq,hi,hm,_,hrho⟩ := pinned_source_input_of_recorded D E H hrecord
  rw [pinned_terminal_rows] at hm
  obtain ⟨view,hv,hd⟩ := pinned_matching_read_of_recorded D E H hrecord
  have same := Option.some.inj (hm.symm.trans hd)
  have hf : i.data.f = FinalMessageValues := by
    rw [same,SelectedOpeningData.data_f]
    change PinnedOpeningPayloads.row31 = FinalMessageValues
    unfold PinnedOpeningPayloads
    rfl
  have hp := product_selected_parameters PinnedOpeningPayloads view.word
    (words pinnedParsed pinnedQueries).final view.functionals view.baseFunctional
    PinnedGamma PinnedKappa Opening0Point Opening1Point
  have hk : i.data.kappa = PinnedKappa := (congrArg (fun d : MatchingSupport.Data WideExact => d.kappa) same).trans hp.1
  have ha0 : i.data.alpha0 = Opening0Point := (congrArg (fun d : MatchingSupport.Data WideExact => d.alpha0) same).trans hp.2.1
  have ha1 : i.data.alpha1 = Opening1Point := (congrArg (fun d : MatchingSupport.Data WideExact => d.alpha1) same).trans hp.2.2
  obtain ⟨v,hv',hw⟩ := AspisWeightsModel.literal_read_relW_eq_optimized LiteralOpeningView.eK
    (pinnedReadRows D E H) i.data hm Final00Point Final01Point Final02Point Final03Point
    Final04Point Final05Point
  have hvv : v = view := Option.some.inj (hv'.symm.trans hv)
  subst v
  rw [hk,ha0,ha1] at hw
  have hcs (j : Fin 10) : (view.semantic.map Prod.snd).getD (15+j.val) 0 =
      ProductSemantic.getD (15+j.val) 0 := by
    exact (terminal_common_challenges_of_recorded D E H hrecord view hv
      ⟨15+j.val,by have := j.isLt; omega⟩).trans (ProductAlphaAt j).symm
  have hc := product_parts_context (E := WideExact) (view.semantic.map Prod.snd)
    ProductSemantic view.circlePoints hcs PinnedKappa Opening0Point Opening1Point
    (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point)
    (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point)
    (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point)
  rw [hc] at hw
  obtain ⟨hz0,hz1⟩ := pinned_product_circles_of_recorded D E H hrecord view hv
  rw [ProductRelationValue view.circlePoints hz0 hz1] at hw
  have hweight : foldAll LiteralOpeningView.eK (FinalRounds.map Prod.fst)
      (AspisAcceptance.natVec (AspisAcceptance.relW i.data)) 0 =
      word 1718327208 935349898 943628357 985991915 1379453465 582783304 1739485201 971687293 := by
    simpa only [FinalRounds,List.map_cons,List.map_nil] using hw
  have hr : SelectedChallengeMap.rhoOf i.rho = PinnedRho := by
    rw [hrho,pinned_rho_tail_of_recorded D E H hrecord]
  refine ⟨i,hq,hi,?_⟩
  unfold AspisAcceptance.FinalCheck AspisAcceptance.claim0
  rw [hr,hf,FinalInitialValue,FinalClaimValue,FinalMessageFold,hweight,ProductQueryWeightValue]
  exact ProductArithmetic

#print axioms product_selected_parameters
#print axioms pinned_input_final_product_of_recorded
end AspisRefine.PinnedArithmetic
