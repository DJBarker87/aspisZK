import AspisSemanticPoseidonConstants
import AspisSemanticSevenFold
set_option autoImplicit false
namespace AspisRefine.Semantic
open AspisV8R15.ExactTowerBase
attribute [local irreducible] R0P.poseidonInternalConstants

/-- Symbolic model-only seven-term fold; no source word indices are normalized. -/
theorem state_internal_even_sum_model (low : Fin 16 → QM31Exact) :
    low 2 * R0P.poseidonInternalConstants 0 +
      low 3 * R0P.poseidonInternalConstants 2 +
      low 4 * R0P.poseidonInternalConstants 4 +
      low 5 * R0P.poseidonInternalConstants 6 +
      low 6 * R0P.poseidonInternalConstants 8 +
      low 7 * R0P.poseidonInternalConstants 10 +
      low 8 * R0P.poseidonInternalConstants 12 =
      (List.ofFn (fun i : Fin 7 => low ⟨i.val+2,by omega⟩ *
        R0P.poseidonInternalConstants ⟨2*i.val+0,by omega⟩)).foldl (·+·) 0 := by
  exact state_seven_fold (fun i : Fin 7 => low ⟨i.val+2,by omega⟩ *
    R0P.poseidonInternalConstants ⟨2*i.val+0,by omega⟩)

/-- Symbolic model-only seven-term fold; no source word indices are normalized. -/
theorem state_internal_odd_sum_model (low : Fin 16 → QM31Exact) :
    low 2 * R0P.poseidonInternalConstants 1 +
      low 3 * R0P.poseidonInternalConstants 3 +
      low 4 * R0P.poseidonInternalConstants 5 +
      low 5 * R0P.poseidonInternalConstants 7 +
      low 6 * R0P.poseidonInternalConstants 9 +
      low 7 * R0P.poseidonInternalConstants 11 +
      low 8 * R0P.poseidonInternalConstants 13 =
      (List.ofFn (fun i : Fin 7 => low ⟨i.val+2,by omega⟩ *
        R0P.poseidonInternalConstants ⟨2*i.val+1,by omega⟩)).foldl (·+·) 0 := by
  exact state_seven_fold (fun i : Fin 7 => low ⟨i.val+2,by omega⟩ *
    R0P.poseidonInternalConstants ⟨2*i.val+1,by omega⟩)

#print axioms state_internal_even_sum_model
#print axioms state_internal_odd_sum_model
end AspisRefine.Semantic
