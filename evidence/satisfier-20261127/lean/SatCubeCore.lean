import EarlyRows
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
open scoped BigOperators
namespace PTOP.Satisfier.CubeCore
open PTOP.EarlyRows Polynomial
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {K : Type} [Field K]

/-- A Boolean equality selector, kept recursive on a symbolic list. -/
def selector : List Bool → List K → K
  | [], _ => 1
  | b :: bs, x => (if b then x.getD 0 0 else 1-x.getD 0 0) * selector bs x.tail

/-- A cube with one Boolean equality selector reads exactly one row. -/
theorem cube_select (bs : List Bool) (f : List K → K) :
    cube bs.length (fun x => selector bs x * f x) =
      f (bs.map (fun b => if b then (1 : K) else 0)) := by
  induction bs generalizing f with
  | nil => simp [selector,cube]
  | cons b bs ih =>
    cases b <;> simp [selector,cube,ih,cube_const]

/-- A nonzero highest coefficient cannot be cancelled by lower terms. -/
theorem exists_nonzero_at_nodes (n : Nat) (nodes : Fin (n+1) → K)
    (hnodes : Function.Injective nodes) (p : Polynomial K)
    (hdegree : p.natDegree ≤ n) (hlead : p.coeff n ≠ 0) :
    ∃ i, p.eval (nodes i) ≠ 0 := by
  classical
  by_contra h
  have hz : ∀ i, p.eval (nodes i) = 0 := by simpa using h
  have hp := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hnodes hz
    (by simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hdegree)
  exact hlead (by rw [hp]; exact Polynomial.coeff_zero _)

/-- Theta varies while semantic/poseidon coefficients stay symbolic. -/
def thetaPolynomial (copy : K) (sem pos : Nat → K) : Polynomial K :=
  C copy * X^28 + (∑ i ∈ Finset.range 24, C (sem i) * X^(i+4)) +
    ∑ i ∈ Finset.range 4, C (pos i) * X^i

theorem theta_degree (copy : K) (sem pos : Nat → K) :
    (thetaPolynomial copy sem pos).natDegree ≤ 28 := by
  unfold thetaPolynomial
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact Polynomial.natDegree_mul_le.trans (by simp)
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      have hi24 := Finset.mem_range.mp hi
      exact Polynomial.natDegree_mul_le.trans (by simp; omega)
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have hi4 := Finset.mem_range.mp hi
    exact Polynomial.natDegree_mul_le.trans (by simp; omega)

theorem theta_leading (copy : K) (sem pos : Nat → K) :
    (thetaPolynomial copy sem pos).coeff 28 = copy := by
  have hs : (∑ i ∈ Finset.range 24, C (sem i) * X^(i+4)).coeff 28 = 0 := by
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    have hi24 := Finset.mem_range.mp hi
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [if_neg (by omega)]
  have hp : (∑ i ∈ Finset.range 4, C (pos i) * X^i).coeff 28 = 0 := by
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    have hi4 := Finset.mem_range.mp hi
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [if_neg (by omega)]
  simp only [thetaPolynomial,Polynomial.coeff_add,hs,hp,
    Polynomial.coeff_C_mul_X_pow,ite_true,add_zero]

theorem theta_eval (copy : K) (sem pos : Nat → K) (t : K) :
    (thetaPolynomial copy sem pos).eval t =
      (copy*t^24 + ∑ i ∈ Finset.range 24, sem i*t^i)*t^4 +
        ∑ i ∈ Finset.range 4, pos i*t^i := by
  simp only [thetaPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_finsetSum,
    pow_add,add_mul,Finset.sum_mul,mul_assoc]
  ring

#print axioms cube_select
#print axioms exists_nonzero_at_nodes
#print axioms theta_degree
#print axioms theta_leading
#print axioms theta_eval
end PTOP.Satisfier.CubeCore
end
