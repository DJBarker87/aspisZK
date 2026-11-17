import AspisPinnedSecondFoldCertificates
import R1NaturalProjection

/-! Symbolic radix-four evaluation interface. Concrete consumers certify one
field operation per cell; no stored-domain evaluator is reduced. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisCircleTensorBinding AspisR1
open scoped BigOperators

/-- One symbolic natural-basis evaluation layer. -/
theorem natural_eval_four {K : Type} [Field K] {n : Nat}
    (a : Fin (4*n) → K) (x : K) :
    naturalEval a x =
      (naturalEval (laneCoefficients n 0 a) (doubledFactor x 2) +
        x * naturalEval (laneCoefficients n 1 a) (doubledFactor x 2)) +
      doubledFactor x 1 *
        (naturalEval (laneCoefficients n 2 a) (doubledFactor x 2) +
          x * naturalEval (laneCoefficients n 3 a) (doubledFactor x 2)) := by
  have h := naturalEval_radix4 a x
  change naturalEval a x = ∑ s : Fin 4,
    ![1,x,doubledFactor x 1,x*doubledFactor x 1] s *
      naturalEval (laneCoefficients n s a) (doubledFactor x 2) at h
  rw [h]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,one_mul,add_zero]
  change naturalEval (laneCoefficients n 0 a) (doubledFactor x 2) +
    (x * naturalEval (laneCoefficients n 1 a) (doubledFactor x 2) +
    (doubledFactor x 1 * naturalEval (laneCoefficients n 2 a) (doubledFactor x 2) +
    x*doubledFactor x 1 * naturalEval (laneCoefficients n 3 a) (doubledFactor x 2))) = _
  ring

theorem natural_eval_one {K : Type} [Field K] (a : Fin 1 → K) (x : K) :
    naturalEval a x = a 0 := by
  rw [naturalEval,Fin.sum_univ_one]
  change a 0 * 1 = a 0
  exact mul_one _

/-- A doubled point, certified without unfolding an earlier doubling. -/
theorem doubled_cell {K : Type} [CommRing K] (x z : K)
    (h : 2*x*x-1=z) : doubledFactor x 1 = z := by
  simpa only [doubledFactor,pow_two,mul_assoc] using h

#print axioms natural_eval_four
#print axioms natural_eval_one
#print axioms doubled_cell
end AspisRefine.PinnedArithmetic
