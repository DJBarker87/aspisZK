import I3InternalLinearModel
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def internalPowerPolynomial (p : Nat → Polynomial QM31Exact) (c : Polynomial QM31Exact) (i : Nat) :=
  if i=0 then (p 0+c)^5 else p i

def internalRoundPolynomial (p : Nat → Polynomial QM31Exact) (c : Polynomial QM31Exact) (i : Nat) :=
  internalLinear (internalPowerPolynomial p c) i

theorem internalPowerPolynomial_degree (p : Nat → Polynomial QM31Exact) (c : Polynomial QM31Exact)
    (i d : Nat) (hi : i<16) (hp : ∀ j, j<16 → (p j).natDegree≤d) (hc : c.natDegree≤d) :
    (internalPowerPolynomial p c i).natDegree≤5*d := by
  unfold internalPowerPolynomial
  split_ifs
  · exact Polynomial.natDegree_pow_le.trans
      (Nat.mul_le_mul_left 5 ((Polynomial.natDegree_add_le _ _).trans (max_le (hp 0 (by decide)) hc)))
  · exact (hp i hi).trans (by omega)

theorem internalRoundPolynomial_degree (p : Nat → Polynomial QM31Exact) (c : Polynomial QM31Exact)
    (i d : Nat) (hi : i<16) (hp : ∀ j, j<16 → (p j).natDegree≤d) (hc : c.natDegree≤d) :
    (internalRoundPolynomial p c i).natDegree≤5*d := by
  apply internalLinear_degree _ i (5*d) hi
  exact fun j hj => internalPowerPolynomial_degree p c j d hj hp hc

#print axioms internalRoundPolynomial_degree
end I3
