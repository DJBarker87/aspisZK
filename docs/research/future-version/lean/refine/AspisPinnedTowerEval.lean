import AspisHonestTowerOperations

/-! Polynomial evaluation projection through the existing quadratic field.
The proof is symbolic in the polynomial and tower parameters. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic

theorem field_polynomial_eval {K : Type} [Field K] (a b : K)
    [Fact (∀ r : K, r ^ 2 ≠ a + b * r)]
    (x : QuadraticAlgebra K a b) (p : Polynomial (QuadraticAlgebra K a b)) :
    @Polynomial.eval _
      (inferInstance : Field (QuadraticAlgebra K a b)).toDivisionRing.toRing.toSemiring x p =
    @Polynomial.eval _ QuadraticAlgebra.instCommSemiring.toSemiring x p := rfl

theorem wide_polynomial_eval (x : AspisWideTower.WideExact)
    (p : Polynomial AspisWideTower.WideExact) :
    @Polynomial.eval _
      (inferInstance : Field AspisWideTower.WideExact).toDivisionRing.toRing.toSemiring x p =
    @Polynomial.eval _ QuadraticAlgebra.instCommSemiring.toSemiring x p :=
  field_polynomial_eval _ _ x p

#print axioms field_polynomial_eval
#print axioms wide_polynomial_eval
end AspisRefine.PinnedArithmetic
