import I3BaseRoundPolynomial
import I3LeadingAbsorptionPolynomial
import I3PoseidonConstantColumns
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def leadingExternalPolynomial (p px : Nat → Polynomial QM31Exact) :=
  poseidonExternal (leadingAbsorptionPolynomial p px)

def leadingPairPackedPolynomial (p px : Nat → Polynomial QM31Exact) (group : Nat) :=
  fullRoundPackedPolynomial
    (fullRoundPolynomial (leadingExternalPolynomial p px)
      (baseConstantsPolynomial aspis_statement.poseidon2.EXTERNAL_INITIAL[0]!))
    (baseConstantsPolynomial aspis_statement.poseidon2.EXTERNAL_INITIAL[1]!) group

theorem leadingExternalPolynomial_degree (p px : Nat → Polynomial QM31Exact) (i : Nat) (hi : i<16)
    (hp : ∀ j, j<16 → (p j).natDegree≤1) (hx : ∀ j, j<16 → (px j).natDegree≤1) :
    (leadingExternalPolynomial p px i).natDegree≤1 := by
  apply poseidonExternal_degree _ i 1 hi
  intro j hj
  exact leadingAbsorptionPolynomial_degree p px 1 j (hp j hj) (hx j hj)

theorem leadingPairPackedPolynomial_degree (p px : Nat → Polynomial QM31Exact) (group : Nat) (hg : group<4)
    (hp : ∀ i, i<16 → (p i).natDegree≤1) (hx : ∀ i, i<16 → (px i).natDegree≤1) :
    (leadingPairPackedPolynomial p px group).natDegree≤25 := by
  apply fullRoundPackedPolynomial_degree _ _ group 5 hg
  · intro i hi
    apply fullRoundPolynomial_degree _ _ i 1 hi
    · exact fun j hj => leadingExternalPolynomial_degree p px j hj hp hx
    · exact fun j _ => baseConstantsPolynomial_degree _ j 1
  · exact fun i _ => baseConstantsPolynomial_degree _ i 5

#print axioms leadingExternalPolynomial_degree
#print axioms leadingPairPackedPolynomial_degree
end I3
