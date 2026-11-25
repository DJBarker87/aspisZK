import I3PoseidonDegreeEnvelope
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def towerPack4 (a b c d : QM31Exact) : QM31Exact := a+towerBasis 1*b+towerBasis 2*c+towerBasis 3*d

def towerPackPolynomial (p : Nat → Polynomial QM31Exact) (start : Nat) :=
  p start+C (towerBasis 1)*p (start+1)+C (towerBasis 2)*p (start+2)+C (towerBasis 3)*p (start+3)

theorem towerPackPolynomial_degree (p : Nat → Polynomial QM31Exact) (start d : Nat)
    (hp : ∀ i, i<4 → (p (start+i)).natDegree≤d) : (towerPackPolynomial p start).natDegree≤d := by
  have muldeg : ∀ j, j<4 → (C (towerBasis j)*p (start+j)).natDegree≤d := by
    intro j hj
    exact Polynomial.natDegree_mul_le.trans (by simpa using hp j hj)
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le _ (muldeg 3 (by decide))
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le _ (muldeg 2 (by decide))
  apply (Polynomial.natDegree_add_le _ _).trans
  exact max_le (by simpa using hp 0 (by decide)) (muldeg 1 (by decide))

theorem towerPackPolynomial_eval (p : Nat → Polynomial QM31Exact) (start : Nat) (x : QM31Exact) :
    (towerPackPolynomial p start).eval x=towerPack4 ((p start).eval x) ((p (start+1)).eval x)
      ((p (start+2)).eval x) ((p (start+3)).eval x) := by
  simp only [towerPackPolynomial,towerPack4,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]

#print axioms towerPackPolynomial_degree
#print axioms towerPackPolynomial_eval
end I3
