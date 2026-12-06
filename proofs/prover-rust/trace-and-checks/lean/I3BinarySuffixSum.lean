import I3SamplePolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators

theorem binary_suffix_sum_split (term : Nat → Polynomial QM31Exact) (n : Nat) :
    sampleSumPolynomial term (2^(n+1))=
      sampleSumPolynomial term (2^n)+sampleSumPolynomial (fun i => term (2^n+i)) (2^n) := by
  have he : 2^(n+1)=2^n+2^n := by rw [pow_succ]; omega
  rw [he]
  exact Finset.sum_range_add term _ _

theorem binary_suffix_eval_split (term : Nat → Polynomial QM31Exact) (n : Nat) (x : QM31Exact) :
    (sampleSumPolynomial term (2^(n+1))).eval x=
      (sampleSumPolynomial term (2^n)).eval x+
        (sampleSumPolynomial (fun i => term (2^n+i)) (2^n)).eval x := by
  rw [binary_suffix_sum_split,Polynomial.eval_add]

#print axioms binary_suffix_sum_split
#print axioms binary_suffix_eval_split
end I3
