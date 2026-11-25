import I3PackedExternalModel
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def fullRoundPackedPolynomial (state constants : Nat → Polynomial QM31Exact) (group : Nat) :=
  packedExternalPolynomial (fun i => (state i+constants i)^5) group

theorem fullRoundPackedPolynomial_degree (state constants : Nat → Polynomial QM31Exact) (group d : Nat)
    (hg : group<4) (hs : ∀ i, i<16 → (state i).natDegree≤d)
    (hc : ∀ i, i<16 → (constants i).natDegree≤d) :
    (fullRoundPackedPolynomial state constants group).natDegree≤5*d := by
  apply packedExternalPolynomial_degree _ group (5*d) hg
  intro i hi
  apply Polynomial.natDegree_pow_le.trans
  exact Nat.mul_le_mul_left 5 ((Polynomial.natDegree_add_le _ _).trans (max_le (hs i hi) (hc i hi)))

#print axioms fullRoundPackedPolynomial_degree
end I3
