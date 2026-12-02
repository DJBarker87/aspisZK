import GuardModelSemanticCompensation
import GuardModelBalancedSemantic

/-! G2 actual canonical compensated semantic entries. Only named public
PivotExcluded/Embedding identifications remain; no semantic-entry premise. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows

 theorem source_layout_compensated_semantics {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0∉c.inactive)
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE) (lane : Fin 10) (row : Fin 1024) :
    modelBalancedSemantic (installSourceLayout c)
      (PTOP.ConcreteSources.aSource qmBase 10 (modelSemanticColumn (installSourceLayout c) lane row)) =
        balancedSemantics (installSourceLayout c) (16+lane.val) row-
        (compensation (installSourceLayout c) lane).1 • balancedSemantics (installSourceLayout c) 27 row-
        (compensation (installSourceLayout c) lane).2 • balancedSemantics (installSourceLayout c) 28 row := by
  rw [model_semantic_column_source (installSourceLayout c) AddedEmbedding,
    map_sub,map_sub,
    linear_scaled_unit (modelBalancedSemantic (installSourceLayout c)) 27 (physicalRow row),
    linear_scaled_unit (modelBalancedSemantic (installSourceLayout c)) 28 (physicalRow row)]
  have hm := source_layout_balanced_m c AddedPivotExcluded lane row
  change modelBalancedSemantic (installSourceLayout c)
    (Pi.single (PTOP.TypedSpecPivot.mLane lane) (Pi.single (physicalRow row) 1))=_ at hm
  rw [hm,source_layout_balanced_g c AddedPivotExcluded row,source_layout_balanced_d c AddedPivotExcluded row]

 def semanticLimbs (v : Fin 271 → QM31) (k : Fin 1084) : M31 :=
  limb (v ⟨k.val/4,by omega⟩) ⟨k.val%4,by omega⟩

 theorem compensated_semanticLimbs {Ch : Type} (c : Public Ch) (lane : Fin 10) (row : Fin 1024) :
    compensated c lane row = semanticLimbs
      (balancedSemantics c (16+lane.val) row-
        (compensation c lane).1 • balancedSemantics c 27 row-
        (compensation c lane).2 • balancedSemantics c 28 row) := by
  generalize he : compensation c lane=ab
  rcases ab with ⟨a,b⟩
  funext k
  simp only [compensated,he,semanticLimbs,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

 theorem source_layout_compensated_limbs {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0∉c.inactive)
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE) (lane : Fin 10) (row : Fin 1024) :
    semanticLimbs (modelBalancedSemantic (installSourceLayout c)
      (PTOP.ConcreteSources.aSource qmBase 10 (modelSemanticColumn (installSourceLayout c) lane row))) =
        compensated (installSourceLayout c) lane row := by
  rw [source_layout_compensated_semantics c AddedPivotExcluded AddedEmbedding,
    compensated_semanticLimbs]

#print axioms source_layout_compensated_semantics
#print axioms compensated_semanticLimbs
#print axioms source_layout_compensated_limbs
end PTOP.GuardModel
