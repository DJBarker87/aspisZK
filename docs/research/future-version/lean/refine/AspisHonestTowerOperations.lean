import AspisOneTxDecision

/-! Symbolic operation projection through a quadratic field instance. This
keeps concrete tower parameters out of definitional normalization. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestTowerOperations

theorem field_mul {K : Type} [Field K] (a b : K)
    [Fact (∀ r : K, r ^ 2 ≠ a + b * r)]
    (x y : QuadraticAlgebra K a b) :
    @HMul.hMul _ _ _ (@instHMul _
      (@instDistribOfSemiring _
        (inferInstance : Field (QuadraticAlgebra K a b)).toSemifield.toCommSemiring.toSemiring).toMul) x y =
    @HMul.hMul _ _ _ (@instHMul _ QuadraticAlgebra.instMul) x y := rfl

theorem wide_mul (x y : AspisWideTower.WideExact) :
    @HMul.hMul _ _ _ (@instHMul _
      (@instDistribOfSemiring _
        (inferInstance : Field AspisWideTower.WideExact).toDivisionRing.toRing.toSemiring).toMul) x y = x * y :=
  field_mul _ _ x y

#print axioms wide_mul
#print axioms field_mul
end AspisRefine.HonestTowerOperations
