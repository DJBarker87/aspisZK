import GuardModelDiagonalLift
import GuardModelSemanticCompensation

/-! Actual local-lift expansion on the canonical compensated source columns.
All coefficients remain symbolic; no square matrix is evaluated. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.EarlyRows
open PTOP.GuardSufficiencyOwnLane PTOP.GuardSufficiencyOwnCoordinates
open PTOP.GuardSufficiencyCompensatedUnit PTOP.GuardSufficiencySourceCompensation

 theorem model_lane_compensation_own {Ch : Type} (c : Public Ch) (lane : Fin 10) :
    (modelLaneOwn c lane).comp (modelCompensation c)=modelLaneOwn c lane := by
  simp only [modelLaneOwn,LinearMap.comp_assoc,model_compensation_own]

 theorem model_semantic_own_all {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive) (lane other : Fin 10) (row : Fin 1024) :
    modelLaneOwn c other (modelSemanticColumn c lane row)=
      if other=lane then balancedRaw c 0 row else 0 := by
  unfold modelSemanticColumn
  rw [←LinearMap.comp_apply,model_lane_compensation_own]
  exact model_unit_own_all c AddedPivotExcluded lane other row

 theorem model_preliminary_semantic {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive) (lane : Fin 10) (row : Fin 1024) :
    modelPreliminary c (sourceOwn qmBaseRead (modelSource c) (modelSemanticColumn c lane row))=
      modelLaneLift c lane (balancedRaw c 0 row) := by
  unfold modelPreliminary
  simp only [LinearMap.sum_apply,LinearMap.comp_apply]
  apply diagonal_lift_sum (modelLaneLift c) _ lane (balancedRaw c 0 row)
  intro other
  exact model_semantic_own_all c AddedPivotExcluded lane other row

 theorem model_local_semantic_expansion {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive) (lane : Fin 10) (row : Fin 1024) :
    modelLocalLift c (sourceOwn qmBaseRead (modelSource c) (modelSemanticColumn c lane row))=
      ∑ j : Fin 112, (((ownMatrix c)⁻¹).mulVec (balancedRaw c 0 row)) j •
        modelSemanticColumn c lane (ownRows j) := by
  rw [modelLocalLift,LinearMap.comp_apply,model_preliminary_semantic c AddedPivotExcluded]
  rw [modelLaneLift,mapped_inverse_source_lift]
  have hm : chartMatrix (fun j => balancedRaw c 0 (ownRows j))=ownMatrix c := rfl
  rw [hm]
  apply Finset.sum_congr rfl
  intro j _
  rw [modelSemanticColumn]

#print axioms model_lane_compensation_own
#print axioms model_semantic_own_all
#print axioms model_preliminary_semantic
#print axioms model_local_semantic_expansion
end PTOP.GuardModel
