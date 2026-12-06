import GuardModelRawSemantic
import GuardModelSemanticBalance

/-! G2 balanced M/G/D entries of the actual source-linear semantic map.
Only the deferred PivotExcluded public-layout identification is retained. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows
open PTOP.GuardBridgeEarlyMGTable

 def modelBalancedSemantic {Ch : Type} (c : Public Ch) : Columns QM31 10 →ₗ[QM31] (Fin 271 → QM31) :=
  (modelRawSemantic c).comp
    (PTOP.GuardBridgeEarlyLinear2.balanceLinear (physicalRow 0) c.inactive)

 theorem modelBalancedSemantic_apply {Ch : Type} (c : Public Ch) (C : Columns QM31 10) :
    modelBalancedSemantic c C=modelRawSemantic c (PTOP.LateRowsPivot.balanceColumnsAt (physicalRow 0) c.inactive C) := rfl

 theorem source_layout_balanced_m {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0∉c.inactive) (j : Fin 10) (row : Fin 1024) :
    modelBalancedSemantic (installSourceLayout c)
      (Pi.single (mLane j) (Pi.single (physicalRow row) 1))=
        balancedSemantics (installSourceLayout c) (16+j.val) row := by
  rw [modelBalancedSemantic_apply]
  exact balanced_semantic_of_units (installSourceLayout c) _ (mLane j)
    (source_layout_raw_m c j) AddedPivotExcluded row

 theorem source_layout_balanced_g {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0∉c.inactive) (row : Fin 1024) :
    modelBalancedSemantic (installSourceLayout c) (Pi.single 27 (Pi.single (physicalRow row) 1))=
      balancedSemantics (installSourceLayout c) 27 row := by
  rw [modelBalancedSemantic_apply]
  exact balanced_semantic_of_units (installSourceLayout c) _ 27
    (source_layout_raw_g c) AddedPivotExcluded row

 theorem source_layout_balanced_d {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0∉c.inactive) (row : Fin 1024) :
    modelBalancedSemantic (installSourceLayout c) (Pi.single 28 (Pi.single (physicalRow row) 1))=
      balancedSemantics (installSourceLayout c) 28 row := by
  rw [modelBalancedSemantic_apply]
  exact balanced_semantic_of_units (installSourceLayout c) _ 28
    (source_layout_raw_d c) AddedPivotExcluded row

#print axioms modelBalancedSemantic_apply
#print axioms source_layout_balanced_m
#print axioms source_layout_balanced_g
#print axioms source_layout_balanced_d
end PTOP.GuardModel
