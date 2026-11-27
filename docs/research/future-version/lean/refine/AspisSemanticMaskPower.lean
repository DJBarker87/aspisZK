import AspisQM31SquareRefine
import AspisQM31MulRefine
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

/-- Exact source addition chain for the explicit mask's degree-26 factor.
The powers remain symbolic; no concrete field value is evaluated. -/
theorem mask_power_26_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ z, aspis_core.state_only_hiding.mask_power_26 x = .ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x ^ 26 := by
  obtain ⟨x2, h2, c2, e2⟩ := qm31_square_refines x hx
  obtain ⟨x4, h4, c4, e4⟩ := qm31_square_refines x2 c2
  obtain ⟨x8, h8, c8, e8⟩ := qm31_square_refines x4 c4
  obtain ⟨x16, h16, c16, e16⟩ := qm31_square_refines x8 c8
  obtain ⟨q, hq, cq, eq⟩ := qm31_mul_refines x16 x8 c16 c8
  obtain ⟨z, hz, cz, ez⟩ := qm31_mul_refines q x2 cq c2
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [aspis_core.state_only_hiding.mask_power_26, h2, h4, h8, h16, hq, hz, bind_ok]
  · rw [ez, eq, e16, e8, e4, e2]
    ring

#print axioms mask_power_26_refines
end AspisRefine.Semantic
