import AspisPinnedArithmeticOpening0
import AspisPinnedArithmeticOpening1

/-! Symbolic boundary projection for the literal seven-coefficient parser. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisR1

theorem opening_boundary (c : Fin 7 → WideExact) :
    TwoRoundComparison.boundary (OpeningPolynomialView.polynomial c) = c 0 + c 4 := by
  exact OpeningPolynomialView.firstPolynomial_boundary c

/-- Prove inverse-four once at the symbolic field level. -/
theorem quarter_of_four_mul {K : Type} [Field K] (h4 : (4 : K) ≠ 0) (a b : K)
    (h : 4*a = b) : a = (4 : K)⁻¹ * b := by
  rw [← h,← mul_assoc,inv_mul_cancel₀ h4,one_mul]

#print axioms opening_boundary
#print axioms quarter_of_four_mul
end AspisRefine.PinnedArithmetic
