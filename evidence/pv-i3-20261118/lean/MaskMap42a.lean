import TerminalMap42b
import OracleMaskLinear41f
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
variable (H : Polynomial QM31Exact →+* Polynomial QM31Exact)
variable (hC : ∀ a, H (C a) = C a)
include hC

theorem writerStage_map42 (initial values : Nat → Polynomial QM31Exact) (exponent : Nat → Nat) (k j : Nat) :
    H (writerStage initial values exponent k j) = writerStage (fun i => H (initial i)) (fun i => H (values i)) exponent k j := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [writerStage]; split_ifs <;> simp only [ih]

theorem maskCoefficientPolynomial_map42 (c1 mask : Nat → Polynomial QM31Exact) (j : Nat) :
    H (maskCoefficientPolynomial c1 mask j) =
    maskCoefficientPolynomial (fun i => H (c1 i)) (fun i => H (mask i)) j := by
  simp only [maskCoefficientPolynomial, maskCoefficients, writerStage_map42 H hC, map_zero, map_mul, hC]

theorem linearSuffix_map42 (p : Nat → Polynomial QM31Exact) (k : Nat) :
    H (linearSuffix p k) = linearSuffix (fun i => H (p i)) k := by simp only [linearSuffix,map_sum]

theorem linearWeighted_map42 (p : Nat → Polynomial QM31Exact) (k : Nat) :
    H (linearWeighted p k) = linearWeighted (fun i => H (p i)) k := by
  simp only [linearWeighted,map_sum,linearSuffix_map42 H hC]

theorem linearFormPolynomial_map42 (a b : QM31Exact) (p : Nat → Polynomial QM31Exact) :
    H (linearFormPolynomial a b p) = linearFormPolynomial a b (fun i => H (p i)) := by
  simp only [linearFormPolynomial,map_add,map_mul,hC,linearSuffix_map42 H hC,linearWeighted_map42 H hC]

theorem maskHornerPolynomial_map42 (coefficients : Fin 27 → Polynomial QM31Exact) (linear : Polynomial QM31Exact) :
    H (maskHornerPolynomial coefficients linear) = maskHornerPolynomial (fun i => H (coefficients i)) (H linear) := by
  simp only [maskHornerPolynomial,map_sum,map_mul,map_pow]

theorem selectedMaskPolynomial_map42 (c1 mask : Nat → Polynomial QM31Exact)
    (g : Polynomial QM31Exact) (point : Nat → Polynomial QM31Exact) :
    H (selectedMaskPolynomial c1 mask g point) =
    selectedMaskPolynomial (fun i => H (c1 i)) (fun i => H (mask i)) (H g) (fun i => H (point i)) := by
  simp only [selectedMaskPolynomial, map_add, map_mul, map_one, map_pow, maskHornerPolynomial_map42 H hC,
    maskCoefficientPolynomial_map42 H hC,linearFormPolynomial_map42 H hC]

attribute [local irreducible] selectedMaskPolynomial

theorem selectedMaskMap41_map42 (coord : Nat → Polynomial QM31Exact) (v : Fin 29 → Polynomial QM31Exact) :
    H (selectedMaskMap41 coord v) = selectedMaskMap41 (fun i => H (coord i)) (fun l => H (v l)) := by
  change H (selectedMaskPolynomial (fun i => v (maskIndex41 i))
      (fun i => v (maskIndex41 (16+i))) (v 27) coord) =
    selectedMaskPolynomial (fun i => H (v (maskIndex41 i)))
      (fun i => H (v (maskIndex41 (16+i)))) (H (v 27)) (fun i => H (coord i))
  exact selectedMaskPolynomial_map42 H hC (fun i => v (maskIndex41 i))
    (fun i => v (maskIndex41 (16+i))) (v 27) coord

#print axioms selectedMaskMap41_map42
end I3
