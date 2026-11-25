import I3ArrayPolynomialUpdate
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def booleanPolynomial (p : Nat → Polynomial QM31Exact) (j : Nat) := p j*p j-p j

def booleanPrefixPolynomial (old p : Nat → Polynomial QM31Exact) (offset : Nat) : Nat → Nat → Polynomial QM31Exact
  | 0 => old
  | k+1 => updatePolynomial (booleanPrefixPolynomial old p offset k) (offset+k) (booleanPolynomial p k)

theorem booleanPrefixPolynomial_succ (old p : Nat → Polynomial QM31Exact) (offset k : Nat) :
    booleanPrefixPolynomial old p offset (k+1)=
      updatePolynomial (booleanPrefixPolynomial old p offset k) (offset+k) (booleanPolynomial p k) := rfl

theorem booleanPolynomial_degree (p : Nat → Polynomial QM31Exact) (d j : Nat)
    (hp : ∀ j, (p j).natDegree ≤ d) : (booleanPolynomial p j).natDegree ≤ 2*d := by
  have hm : (p j*p j).natDegree ≤ 2*d := Polynomial.natDegree_mul_le.trans (by have := hp j; omega)
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le hm ((hp j).trans (by omega)))

theorem booleanPrefixPolynomial_degree (old p : Nat → Polynomial QM31Exact) (offset k j d : Nat)
    (ho : ∀ j, (old j).natDegree ≤ 2*d) (hp : ∀ j, (p j).natDegree ≤ d) :
    (booleanPrefixPolynomial old p offset k j).natDegree ≤ 2*d := by
  induction k with
  | zero => exact ho j
  | succ k ih =>
    rw [booleanPrefixPolynomial_succ]
    exact updatePolynomial_degree _ _ _ j _ ih (booleanPolynomial_degree p d k hp)

#print axioms booleanPolynomial_degree
#print axioms booleanPrefixPolynomial_degree
end I3
