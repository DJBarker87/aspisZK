import I3MaskCoefficientEval
import I3MaskPower
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def selectedMaskPolynomial (c1 mask : Nat → Polynomial QM31Exact)
    (g : Polynomial QM31Exact) (point : Nat → Polynomial QM31Exact) : Polynomial QM31Exact :=
  maskHornerPolynomial (fun i => maskCoefficientPolynomial c1 mask i.val) (linearFormPolynomial 3 22 point)+
    (1+(linearFormPolynomial 275 150 point)^26)*g

theorem selectedMaskPolynomial_degree (c1 mask : Nat → Polynomial QM31Exact)
    (g : Polynomial QM31Exact) (point : Nat → Polynomial QM31Exact)
    (hc : ∀ i, i<16 → (c1 i).natDegree≤1) (hm : ∀ i, i<10 → (mask i).natDegree≤1)
    (hg : g.natDegree≤1) (hp : ∀ i, i<10 → (point i).natDegree≤1) :
    (selectedMaskPolynomial c1 mask g point).natDegree≤27 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact maskHornerPolynomial_degree _ _ (fun i => maskCoefficientPolynomial_degree c1 mask hc hm i.val)
      (linearFormPolynomial_degree 3 22 point hp)
  · have hl := linearFormPolynomial_degree 275 150 point hp
    have hpow := Polynomial.natDegree_pow_le (p:=linearFormPolynomial 275 150 point) (n:=26)
    have hadd := Polynomial.natDegree_add_le (1 : Polynomial QM31Exact) ((linearFormPolynomial 275 150 point)^26)
    have hmul := Polynomial.natDegree_mul_le (p:=1+(linearFormPolynomial 275 150 point)^26) (q:=g)
    simp only [Polynomial.natDegree_one] at hadd
    omega

#print axioms selectedMaskPolynomial_degree
end I3
