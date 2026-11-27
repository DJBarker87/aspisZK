import I3PackedLocalPolynomial
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators

def packedGroupPolynomial (p : Nat → Polynomial QM31Exact) (group : Nat) :=
  packedLocalPolynomial (fun i => p (4*group+i))

def packedExternalPolynomial (p : Nat → Polynomial QM31Exact) (group : Nat) :=
  packedGroupPolynomial p group+∑ g : Fin 4, packedGroupPolynomial p g.val

theorem packedGroupPolynomial_degree (p : Nat → Polynomial QM31Exact) (group d : Nat) (hg : group<4)
    (hp : ∀ i, i<16 → (p i).natDegree≤d) : (packedGroupPolynomial p group).natDegree≤d := by
  apply packedLocalPolynomial_degree
  intro i hi
  exact hp _ (by omega)

theorem packedExternalPolynomial_degree (p : Nat → Polynomial QM31Exact) (group d : Nat) (hg : group<4)
    (hp : ∀ i, i<16 → (p i).natDegree≤d) : (packedExternalPolynomial p group).natDegree≤d := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le (packedGroupPolynomial_degree p group d hg hp)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro g _
  exact packedGroupPolynomial_degree p g.val d g.isLt hp

#print axioms packedGroupPolynomial_degree
#print axioms packedExternalPolynomial_degree
end I3
