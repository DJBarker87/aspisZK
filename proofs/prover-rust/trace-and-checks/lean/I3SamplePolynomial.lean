import I3MorePolynomialOperations
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators

def sampleSumPolynomial (term : Nat → Polynomial QM31Exact) (n : Nat) := ∑ i ∈ Finset.range n, term i

theorem sampleSumPolynomial_succ (term : Nat → Polynomial QM31Exact) (n : Nat) :
    sampleSumPolynomial term (n+1)=sampleSumPolynomial term n+term n := Finset.sum_range_succ _ _

theorem sampleSumPolynomial_degree (term : Nat → Polynomial QM31Exact) (n d : Nat)
    (ht : ∀ i, i < n → (term i).natDegree ≤ d) : (sampleSumPolynomial term n).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact ht i (Finset.mem_range.mp hi)

theorem sampleSumPolynomial_eval (term : Nat → Polynomial QM31Exact) (n : Nat) (x : QM31Exact) :
    (sampleSumPolynomial term n).eval x=∑ i ∈ Finset.range n, (term i).eval x := by
  simp only [sampleSumPolynomial,Polynomial.eval_finsetSum]

#print axioms sampleSumPolynomial_degree
#print axioms sampleSumPolynomial_eval
end I3
