import OracleMaskLinear41d
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem selectedMaskMap_sum41 (coord : Nat → Polynomial QM31Exact)
    (v : Fin 29 → Polynomial QM31Exact) :
    selectedMaskMap41 coord v = ∑ l : Fin 29,
      v l * selectedMaskMap41 coord (Pi.single l 1) := by
  classical
  have hv : (∑ l : Fin 29, v l • Pi.single l (1 : Polynomial QM31Exact)) = v := by
    funext j
    simp [Pi.single_apply]
  calc
    selectedMaskMap41 coord v = selectedMaskMap41 coord
        (∑ l : Fin 29, v l • Pi.single l (1 : Polynomial QM31Exact)) := by rw [hv]
    _ = ∑ l : Fin 29, v l * selectedMaskMap41 coord (Pi.single l 1) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro l hl
      simp only [map_smul, smul_eq_mul]

#print axioms selectedMaskMap_sum41
end I3
