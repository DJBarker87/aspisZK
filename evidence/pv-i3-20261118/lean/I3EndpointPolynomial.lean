import I3LiftM31
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def endpointValuePolynomial (old : Nat → Polynomial QM31Exact) (selector pattern : Polynomial QM31Exact)
    (tag : QM31Exact) (slot j : Nat) := if j=slot then old j+selector*(C tag+pattern) else old j

def endpointWeightPolynomial (old : Nat → Polynomial QM31Exact) (selector : Polynomial QM31Exact)
    (weight : QM31Exact) (slot j : Nat) := if j=slot then old j+selector*C weight else old j

theorem endpointValuePolynomial_degree (old : Nat → Polynomial QM31Exact) (selector pattern : Polynomial QM31Exact)
    (tag : QM31Exact) (slot j : Nat) (ho : ∀ i, (old i).natDegree≤2)
    (hs : selector.natDegree≤1) (hp : pattern.natDegree≤1) :
    (endpointValuePolynomial old selector pattern tag slot j).natDegree≤2 := by
  unfold endpointValuePolynomial
  split_ifs
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le (ho j)
    have hadd : (C tag+pattern).natDegree≤1 := (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) hp)
    exact Polynomial.natDegree_mul_le.trans (by omega)
  · exact ho j

theorem endpointWeightPolynomial_degree (old : Nat → Polynomial QM31Exact) (selector : Polynomial QM31Exact)
    (weight : QM31Exact) (slot j : Nat) (ho : ∀ i, (old i).natDegree≤1)
    (hs : selector.natDegree≤1) :
    (endpointWeightPolynomial old selector weight slot j).natDegree≤1 := by
  unfold endpointWeightPolynomial
  split_ifs
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le (ho j)
      (Polynomial.natDegree_mul_le.trans (by simpa using hs)))
  · exact ho j

#print axioms endpointValuePolynomial_degree
#print axioms endpointWeightPolynomial_degree
end I3
