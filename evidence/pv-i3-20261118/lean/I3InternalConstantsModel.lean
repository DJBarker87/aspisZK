import I3InternalRoundPair
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators

def internalConstantPolynomial (low : Nat → Polynomial QM31Exact) (parity : Nat) : Polynomial QM31Exact :=
  ∑ k ∈ Finset.range 7, low (k+2)*C (baseToQ (absM31 aspis_statement.poseidon2.INTERNAL[2*k+parity]!))

theorem internalConstantPolynomial_degree (low : Nat → Polynomial QM31Exact) (parity d : Nat)
    (hl : ∀ j, j<16 → (low j).natDegree≤d) : (internalConstantPolynomial low parity).natDegree≤d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hklt := Finset.mem_range.mp hk
  exact Polynomial.natDegree_mul_le.trans (by simpa using hl (k+2) (by omega))

theorem interpolatedInternalModel_degree (p low : Nat → Polynomial QM31Exact) (i : Nat) (hi : i<16)
    (hp : ∀ j, j<16 → (p j).natDegree≤1) (hl : ∀ j, j<16 → (low j).natDegree≤1) :
    (internalRoundPolynomial (internalRoundPolynomial p (internalConstantPolynomial low 0))
      (internalConstantPolynomial low 1) i).natDegree≤25 := by
  exact internal_round_pair_degree p _ _ i hi hp
    (internalConstantPolynomial_degree low 0 1 hl) (internalConstantPolynomial_degree low 1 1 hl)

#print axioms internalConstantPolynomial_degree
#print axioms interpolatedInternalModel_degree
end I3
