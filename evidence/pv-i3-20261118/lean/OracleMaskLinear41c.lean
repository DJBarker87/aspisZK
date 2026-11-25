import OracleMaskLinear41b
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem selectedMask_add41 (a b c d : Nat → Polynomial QM31Exact)
    (g h : Polynomial QM31Exact) (coord : Nat → Polynomial QM31Exact) :
    selectedMaskPolynomial (fun i => a i+b i) (fun i => c i+d i) (g+h) coord =
      selectedMaskPolynomial a c g coord + selectedMaskPolynomial b d h coord := by
  simp only [selectedMaskPolynomial, maskHornerPolynomial, maskCoefficient_add41,
    add_mul, Finset.sum_add_distrib, mul_add]
  ring

theorem selectedMask_mul41 (t : Polynomial QM31Exact) (a b : Nat → Polynomial QM31Exact)
    (g : Polynomial QM31Exact) (coord : Nat → Polynomial QM31Exact) :
    selectedMaskPolynomial (fun i => t*a i) (fun i => t*b i) (t*g) coord =
      t * selectedMaskPolynomial a b g coord := by
  simp only [selectedMaskPolynomial, maskHornerPolynomial, maskCoefficient_mul41]
  have hsum : (∑ i : Fin 27, (t * maskCoefficientPolynomial a b i.val) *
      (linearFormPolynomial 3 22 coord)^i.val) =
      t * (∑ i : Fin 27, maskCoefficientPolynomial a b i.val *
      (linearFormPolynomial 3 22 coord)^i.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum]
  ring

#print axioms selectedMask_add41
#print axioms selectedMask_mul41
end I3
