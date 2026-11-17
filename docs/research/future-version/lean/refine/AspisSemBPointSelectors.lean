import AspisSemanticSelectorModel
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- SEM-B consumer name for the landed complete point constructor and its
model identity. Only the ten coordinates' arithmetic domain is required. -/
theorem SemBFact_Selectors_boxed_at_point (point : Array aspis_core.field.QM31 10#usize)
    (hc : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ s, Selectors.boxed_at_point point=.ok s ∧
      (∀ j, CanonQM31 (arrayAt s.high j)) ∧ (∀ j, CanonQM31 (arrayAt s.low j)) ∧
      absSelectors s=R0P.copySelectors (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) ∧
      R0P.copySelectorRow (absSelectors s)=R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j)) :=
  point_selectors_model point hc

theorem SemBFact_Selectors_at_point (point : Array aspis_core.field.QM31 10#usize)
    (hc : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ s, Selectors.at_point point=.ok s ∧
      (∀ j, CanonQM31 (arrayAt s.high j)) ∧ (∀ j, CanonQM31 (arrayAt s.low j)) ∧
      absSelectors s=R0P.copySelectors (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) ∧
      R0P.copySelectorRow (absSelectors s)=R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j)) :=
  point_selectors_model point hc

#check SemBFact_Selectors_boxed_at_point
#check SemBFact_Selectors_at_point
#print axioms SemBFact_Selectors_boxed_at_point
#print axioms SemBFact_Selectors_at_point
end AspisRefine.Semantic
