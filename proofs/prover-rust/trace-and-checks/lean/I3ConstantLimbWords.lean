import I3PoseidonMatrixWords
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Three canonical products fit in an unsigned 64-bit accumulator. -/
theorem constant_limb_sum_bound (a b c u v w : Nat)
    (ha : a<2147483647) (hb : b<2147483647) (hc : c<2147483647)
    (hu : u<2147483647) (hv : v<2147483647) (hw : w<2147483647) :
    a*u+b*v+c*w<2^64 := by
  have h0 : a*u≤2147483646*2147483646 := Nat.mul_le_mul (by omega) (by omega)
  have h1 : b*v≤2147483646*2147483646 := Nat.mul_le_mul (by omega) (by omega)
  have h2 : c*w≤2147483646*2147483646 := Nat.mul_le_mul (by omega) (by omega)
  omega

def threeConstantPolynomial (a b c : Polynomial QM31Exact) (u v w : M31Exact) :=
  a*C (baseToQ u)+b*C (baseToQ v)+c*C (baseToQ w)

theorem threeConstantPolynomial_degree (a b c : Polynomial QM31Exact) (u v w : M31Exact)
    (d : Nat) (ha : a.natDegree≤d) (hb : b.natDegree≤d) (hc : c.natDegree≤d) :
    (threeConstantPolynomial a b c u v w).natDegree≤d := by
  have hmul : ∀ p : Polynomial QM31Exact, ∀ k : QM31Exact, p.natDegree≤d → (p*C k).natDegree≤d := by
    intro p k hp
    exact Polynomial.natDegree_mul_le.trans (by simpa using hp)
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le (hmul a _ ha) (hmul b _ hb))) (hmul c _ hc))

#print axioms constant_limb_sum_bound
#print axioms threeConstantPolynomial_degree
end I3
