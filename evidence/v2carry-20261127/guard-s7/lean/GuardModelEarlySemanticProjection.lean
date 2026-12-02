import GuardModelCompensatedSemantic
import GuardModelEarlyMap
import GuardModelSourceShape
import GuardModelSourceLayout

/-! G2 actual early-map coordinates from the canonical source. The generic
source shape is discharged at the explicit source-layout constructor. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.GuardBridgeEarlyLimbs PTOP.GuardBridgeEarlySourceChart

 theorem canonical_source_aColumns {K : Type} [Field K] (base : Subfield K)
    (a : PTOP.ConcreteSources.A base 10) :
    aColumns (PTOP.ConcreteSources.aSource base 10 a)=PTOP.ConcreteSources.aSource base 10 a := by
  funext lane row
  by_cases h : aLane lane
  · simp only [aColumns,if_pos h]
  · have hm : ¬(16≤lane.val ∧ lane.val<26) := fun he => h (Or.inl he)
    have h27 : lane.val≠27 := fun he => h (Or.inr (Or.inl he))
    have h28 : lane.val≠28 := fun he => h (Or.inr (Or.inr he))
    simp [aColumns,h,PTOP.ConcreteSources.aSource,hm,h27,h28]

 theorem semanticLimbs_coordinates (v : Fin 271 → QM31) : semanticLimbs v=toLimbs qmCoordinates v := rfl

 theorem modelEarlyMap_semantic_projection {Ch : Type} (c : Public Ch)
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c)
    (AddedLinearSourceShape : PTOP.EndLinkPivot.linearSourceShape (physicalRow 0) c
      (PTOP.ConcreteSources.aSource qmBase 10)) (a : PTOP.ConcreteSources.A qmBase 10) :
    modelEarlyMap c AddedGeometry a=
      semanticLimbs (modelBalancedSemantic c (PTOP.ConcreteSources.aSource qmBase 10 a)) := by
  have hc : aColumns (balanceColumnsAt (physicalRow 0) c.inactive
      (PTOP.ConcreteSources.aSource qmBase 10 a))=
      balanceColumnsAt (physicalRow 0) c.inactive (PTOP.ConcreteSources.aSource qmBase 10 a) := by
    rw [←balance_a,canonical_source_aColumns]
  rw [modelBalancedSemantic_apply,←hc,semanticLimbs_coordinates]
  funext k
  let j : Fin 271 := ⟨k.val/4,by omega⟩
  let h : Fin 4 := ⟨k.val%4,by omega⟩
  have hk : limbIndex j h=k := by apply Fin.ext; dsimp [limbIndex,j,h]; omega
  rw [←hk,limb_round,modelEarlyMap_apply,modelRawSemantic,rawSemanticLinear_apply]
  have he := PTOP.GuardBridgeEarlyModelInstance2.concrete_source_coordinate
    (physicalRow 0) qmBase c AddedGeometry AddedLinearSourceShape qmCoordinates a j h
  simpa only [modelEarlyCoordinates,sourceInitial,sourceOracle] using he

 theorem source_layout_early_semantic_projection {Ch : Type} (c : Public Ch)
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) (installSourceLayout c))
    (a : PTOP.ConcreteSources.A qmBase 10) :
    modelEarlyMap (installSourceLayout c) AddedGeometry a=
      semanticLimbs (modelBalancedSemantic (installSourceLayout c) (PTOP.ConcreteSources.aSource qmBase 10 a)) :=
  modelEarlyMap_semantic_projection (installSourceLayout c) AddedGeometry
    (installed_linearSourceShape (sourceLayoutOnly c) sourceNodes_injective) a

 theorem source_layout_early_compensated {Ch : Type} (c : Public Ch)
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) (installSourceLayout c))
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE) (lane : Fin 10) (row : Fin 1024) :
    modelEarlyMap (installSourceLayout c) AddedGeometry (modelSemanticColumn (installSourceLayout c) lane row)=
      compensated (installSourceLayout c) lane row := by
  rw [source_layout_early_semantic_projection c AddedGeometry,
    source_layout_compensated_limbs c AddedGeometry.1 AddedEmbedding]

#print axioms canonical_source_aColumns
#print axioms semanticLimbs_coordinates
#print axioms modelEarlyMap_semantic_projection
#print axioms source_layout_early_semantic_projection
#print axioms source_layout_early_compensated
end PTOP.GuardModel
