import AspisSemBPatterns
import AspisSemBWindowAbort
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

/-- Exact consumer interface for the reachable wrapper, preserving the model
and the arithmetic/map domains of the producer. -/
theorem SemBFact_pattern_values (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (o : Array aspis_core.field.QM31 16#usize) (lambda : aspis_core.field.QM31)
    (co : ∀ j, CanonQM31 (arrayAt o j)) (cl : CanonQM31 lambda) :
    ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values o lambda=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 14, absQM31 (arrayAt out j)=
        R0P.copyPatternValuesLiteral (fun k => absQM31 (arrayAt o k)) (absQM31 lambda) j) := by
  simpa only [aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values] using
    SemBFact_pattern_values_windowed contract o lambda co cl

/-- Whole canonical selector-row domain, composing the previously checked
row producer and its complementary native abort into a single consumer theorem. -/
theorem SemBFact_Selectors_row (s : Selectors) (row : Usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    if hr : row.val<1024 then
      ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s row=.ok out ∧
        CanonQM31 out ∧ absQM31 out=R0P.copySelectorRow (absSelectors s) ⟨row.val,hr⟩
    else aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s row=.fail .arrayOutOfBounds := by
  split
  · exact selector_row_refines s row _ ch cl
  · exact selector_row_outside s row (by omega)

#print axioms SemBFact_pattern_values
#print axioms SemBFact_Selectors_row
end AspisRefine.Semantic
