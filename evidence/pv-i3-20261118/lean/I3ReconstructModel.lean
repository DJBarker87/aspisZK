import I3ArrayIndexPolynomial
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators

def reconstructionPolynomial (p : Nat → Polynomial QM31Exact) (n : Nat) : Polynomial QM31Exact :=
  ∑ j ∈ Finset.range n, p j*C (2^j)

theorem reconstructionPolynomial_succ (p : Nat → Polynomial QM31Exact) (n : Nat) :
    reconstructionPolynomial p (n+1)=reconstructionPolynomial p n+p n*C (2^n) := Finset.sum_range_succ _ _

theorem reconstructionPolynomial_degree (p : Nat → Polynomial QM31Exact) (n d : Nat)
    (hp : ∀ j, j < n → (p j).natDegree ≤ d) : (reconstructionPolynomial p n).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,Nat.add_zero] using hp j (Finset.mem_range.mp hj))

theorem reconstruction_horner_step (p : Nat → Polynomial QM31Exact) (x a : QM31Exact) (k : Nat) :
    (a+a+(p k).eval x)*2^k+(reconstructionPolynomial p k).eval x=
      a*2^(k+1)+(reconstructionPolynomial p (k+1)).eval x := by
  rw [reconstructionPolynomial_succ,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,pow_succ]
  ring

#print axioms reconstructionPolynomial_degree
#print axioms reconstruction_horner_step
end I3
