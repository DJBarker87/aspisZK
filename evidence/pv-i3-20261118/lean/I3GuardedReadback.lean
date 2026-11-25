import I3ArrayDefault
import I3EmptyRootMap
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def guardedPolynomial (p : Nat → Polynomial QM31Exact) (n j : Nat) :=
  if j < n then p j else 0

theorem guarded_polynomial_readback {n : Usize} (a : Array aspis_core.field.QM31 n)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < n.val → (p j).eval x=absQM31 a[j]!) :
    ∀ j, (guardedPolynomial p n.val j).eval x=absQM31 a[j]! := by
  intro j
  by_cases hj : j < n.val
  · simpa only [guardedPolynomial,if_pos hj] using ep j hj
  · rw [guardedPolynomial,if_neg hj,array_default_ge a j (by omega),absQM31_default,Polynomial.eval_zero]

theorem guardedPolynomial_degree (p : Nat → Polynomial QM31Exact) (n d : Nat)
    (hp : ∀ j, j < n → (p j).natDegree ≤ d) (j : Nat) :
    (guardedPolynomial p n j).natDegree ≤ d := by
  unfold guardedPolynomial
  split_ifs with hj
  · exact hp j hj
  · simp

#print axioms guarded_polynomial_readback
#print axioms guardedPolynomial_degree
end I3
