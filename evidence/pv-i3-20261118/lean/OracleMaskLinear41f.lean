import OracleMaskLinear41d
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem selectedMask_congr41 (a b c d : Nat → Polynomial QM31Exact)
    (g h : Polynomial QM31Exact) (coord : Nat → Polynomial QM31Exact)
    (ha : ∀ i, i < 16 → a i = b i) (hc : ∀ i, i < 10 → c i = d i) (hg : g = h) :
    selectedMaskPolynomial a c g coord = selectedMaskPolynomial b d h coord := by
  have hcoeff (j : Nat) : maskCoefficientPolynomial a c j = maskCoefficientPolynomial b d j := by
    unfold maskCoefficientPolynomial maskCoefficients
    apply writerStage_congr
    · apply writerStage_congr
      · rfl
      · intro i hi
        rw [ha i hi]
    · intro i hi
      rw [hc i hi]
  simp only [selectedMaskPolynomial, maskHornerPolynomial, hcoeff, hg]

theorem selectedMaskMap_actual41 (columns : QColumns) (coord : Nat → Polynomial QM31Exact) :
    selectedMaskMap41 coord (fun l => claimAtPolynomial columns (fun i : Fin 10 => coord i.val) 0 l.val) =
      actualMaskPolynomial columns coord := by
  unfold selectedMaskMap41 actualMaskPolynomial
  apply selectedMask_congr41
  · intro i hi
    simp only [maskIndex41, Nat.mod_eq_of_lt (by omega : i < 29)]
  · intro i hi
    simp only [maskIndex41, Nat.mod_eq_of_lt (by omega : 16+i < 29)]
  · rfl

#print axioms selectedMask_congr41
#print axioms selectedMaskMap_actual41
end I3
