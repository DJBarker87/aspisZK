import AspisPinnedArithmeticCertificates
import R1JointFunctionalBinding

/-! Symbolic Horner interface for the actual joint-functional claimed value. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1
open scoped BigOperators

theorem horner_zero_cell {K : Type} [Semiring K] (c x : K) : c+x*0 = c := by
  rw [mul_zero,add_zero]

theorem weighted_horner {K : Type} [CommSemiring K] {n : Nat} (c : Fin n → K) (x : K) :
    (∑ i : Fin n, x^i.val*c i) = horner x (List.ofFn c) := by
  rw [horner_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem claimed_value_horner {K : Type} [Field K]
    (Y : Fin 6 → Fin 29 → K) (c0 gamma kappa : K) :
    JointFunctionalBinding.claimedValue Y c0 gamma kappa =
      horner kappa (c0 :: List.ofFn (fun j => horner gamma (List.ofFn (Y j)))) := by
  rw [JointFunctionalBinding.claimedValue,horner,horner_ofFn]
  simp_rw [← weighted_horner]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

#print axioms horner_zero_cell
#print axioms weighted_horner
#print axioms claimed_value_horner
end AspisRefine.PinnedArithmetic
