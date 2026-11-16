import AspisDigFieldNeeds
import AspisQM31InverseRefine
import AspisTowerAddRefine

/-! P0-ABS discharges the exact circle-operation handoff, including canonical
closure and both branches of the optional inverse. No field contract remains. -/
set_option autoImplicit false
namespace AspisRefine

theorem fieldFact_QM31_mul : FieldFact_QM31_mul := qm31_mul_refines

theorem fieldFact_QM31_square : FieldFact_QM31_square := qm31_square_refines

theorem fieldFact_QM31_add : FieldFact_QM31_add := qm31_add_refines

theorem fieldFact_QM31_sub : FieldFact_QM31_sub := qm31_sub_refines

theorem fieldFact_QM31_try_inv : FieldFact_QM31_try_inv := by
  intro x hx
  exact ⟨qm31_try_inv_abs_zero_none x hx, qm31_try_inv_refines x hx⟩

#print axioms fieldFact_QM31_mul
#print axioms fieldFact_QM31_square
#print axioms fieldFact_QM31_add
#print axioms fieldFact_QM31_sub
#print axioms fieldFact_QM31_try_inv
end AspisRefine
