import I3PoseidonFullPair
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem full_round_pair_degree (p c0 c1 : Nat → Polynomial QM31Exact) (j : Nat) (hj : j<16)
    (hp : ∀ i, i<16 → (p i).natDegree≤1)
    (hc0 : ∀ i, i<16 → (c0 i).natDegree≤1) (hc1 : ∀ i, i<16 → (c1 i).natDegree≤1) :
    (fullRoundPolynomial (fullRoundPolynomial p c0) c1 j).natDegree≤25 := by
  apply fullRoundPolynomial_degree _ _ j 5 hj
  · intro i hi
    exact fullRoundPolynomial_degree p c0 i 1 hi hp hc0
  · intro i hi
    exact (hc1 i hi).trans (by decide)

def projectedPairPolynomial (p c0 c1 : Nat → Polynomial QM31Exact) (j : Nat)
    (target selector eq : Polynomial QM31Exact) :=
  eq*(selector*(target-fullRoundPolynomial (fullRoundPolynomial p c0) c1 j))

theorem projectedPairPolynomial_degree (p c0 c1 : Nat → Polynomial QM31Exact) (j : Nat) (hj : j<16)
    (hp : ∀ i, i<16 → (p i).natDegree≤1)
    (hc0 : ∀ i, i<16 → (c0 i).natDegree≤1) (hc1 : ∀ i, i<16 → (c1 i).natDegree≤1)
    (target selector eq : Polynomial QM31Exact)
    (ht : target.natDegree≤10) (hs : selector.natDegree≤1) (he : eq.natDegree≤1) :
    (projectedPairPolynomial p c0 c1 j target selector eq).natDegree≤27 := by
  have pairBound := full_round_pair_degree p c0 c1 j hj hp hc0 hc1
  have diffBound : (target-fullRoundPolynomial (fullRoundPolynomial p c0) c1 j).natDegree≤25 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) pairBound)
  have selectedBound : (selector*(target-fullRoundPolynomial (fullRoundPolynomial p c0) c1 j)).natDegree≤26 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  exact Polynomial.natDegree_mul_le.trans (by omega)

#print axioms full_round_pair_degree
#print axioms projectedPairPolynomial_degree
end I3
