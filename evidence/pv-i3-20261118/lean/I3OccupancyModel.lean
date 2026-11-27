import I3ArrayPolynomialUpdate
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def occupancyInitialPolynomial (input output : Polynomial QM31Exact) (p : Nat → Polynomial QM31Exact) :=
  updatePolynomial (updatePolynomial (updatePolynomial (fun _ => 0) 0
    ((input+output)*(p 0*(p 0-1)))) 1 ((input+output)*(p 9*p 1-p 0))) 2 ((input+output)*((1-p 0)*p 1))

def occupancyPrefixPolynomial (old p : Nat → Polynomial QM31Exact) (m b : Polynomial QM31Exact) : Nat → Nat → Polynomial QM31Exact
  | 0 => old
  | k+1 => updatePolynomial (occupancyPrefixPolynomial old p m b k) (3+k) (b*(m*p (2+k)))

def occupancyPolynomial (input output : Polynomial QM31Exact) (expected : QM31Exact) (p : Nat → Polynomial QM31Exact) :=
  updatePolynomial (occupancyPrefixPolynomial (occupancyInitialPolynomial input output p) p (1-p 0) (input+output) 8)
    11 (input*(p 10*(1-p 0))+output*(p 0-C expected))

theorem occupancyPrefixPolynomial_succ (old p : Nat → Polynomial QM31Exact) (m b : Polynomial QM31Exact) (k : Nat) :
    occupancyPrefixPolynomial old p m b (k+1)=
      updatePolynomial (occupancyPrefixPolynomial old p m b k) (3+k) (b*(m*p (2+k))) := rfl

theorem occupancyPrefixPolynomial_degree (old p : Nat → Polynomial QM31Exact) (m b : Polynomial QM31Exact)
    (ho : ∀ j, (old j).natDegree ≤ 4) (hp : ∀ j, (p j).natDegree ≤ 1)
    (hm : m.natDegree ≤ 1) (hb : b.natDegree ≤ 2) (k j : Nat) :
    (occupancyPrefixPolynomial old p m b k j).natDegree ≤ 4 := by
  induction k with
  | zero => exact ho j
  | succ k ih =>
    rw [occupancyPrefixPolynomial_succ]
    apply updatePolynomial_degree _ _ _ j 4 ih
    have hinner : (m*p (2+k)).natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by have := hp (2+k); omega)
    exact Polynomial.natDegree_mul_le.trans (by omega)

#print axioms occupancyPrefixPolynomial_degree
end I3
