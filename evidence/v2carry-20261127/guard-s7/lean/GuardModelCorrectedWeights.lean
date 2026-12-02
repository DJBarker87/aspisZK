import GuardModelCorrectedDefs
import GuardModelInactiveCore
import GuardModelFunctionalCore
import GuardSufficiencySourceNativePQ

/-! Source-entry join for all seven corrected public weights. This is
mathematical specification algebra, not a Rust routine attachment. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows PTOP.ProtocolRecords
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

theorem fixed_weight_source {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive)
    (kind : Fin 7) (row : Fin 10 → Bool) :
    weightAtFixed c kind row =
      PTOP.LateRowsPivot.functionals c.order c.first (physicalRow 0) c.inactive
        c.alpha c.shift c.zx c.zy kind (Pi.single row 1) := by
  have hextra : PTOP.LateRows.extraCoefficients c.order c.first =
      PTOP.LateRowsPivot.extraCoefficients (F:=QM31) c.order c.first := by
    apply LinearMap.ext
    intro D
    exact extraCoefficients_pivot_eq c.order c.first D
  fin_cases kind
  · change (if row ∈ insert (physicalRow 0) c.inactive then 1 else 0) = _
    exact (inactive_unit_indicator (physicalRow 0) c.inactive AddedPivotExcluded row).symm
  all_goals
    simp [weightAtFixed,weightAt,PTOP.LateRows.functionals,PTOP.LateRowsPivot.functionals,
      hextra,coefficient_pivot_eq,circle_pivot_eq (r:=256)]

theorem fixed_publicWeight_source {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) :
    publicWeightFixed c = PTOP.SpecAttemptPivot.weights (physicalRow 0) c := by
  funext j
  unfold publicWeightFixed PTOP.SpecAttemptPivot.weights
  apply Finset.sum_congr rfl
  intro kind _
  rw [fixed_weight_source c AddedPivotExcluded,AddedEmbedding]
  rfl

theorem fixed_sourceRaw {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (kind : Fin 7) (j : Fin 1024) :
    PTOP.GuardSufficiencySourceNativePQ.sourceRaw (physicalRow 0) c kind j =
      embed (weightAtFixed c kind (c.order j)) := by
  rw [fixed_weight_source c AddedPivotExcluded]
  simp only [PTOP.GuardSufficiencySourceNativePQ.sourceRaw,
    PTOP.LateRowsPivot.rawVector,AddedEmbedding,embed]

#print axioms fixed_weight_source
#print axioms fixed_publicWeight_source
#print axioms fixed_sourceRaw
end PTOP.GuardModel
