import AspisSemanticPoseidonFullRound
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- Each literal source initial constant is in the named arithmetic domain. -/
theorem state_initial_constant_bound (r : Fin 4) (j : Fin 16) :
    (arrayAt (arrayAt aspis_statement.poseidon2.EXTERNAL_INITIAL r) j).val < 2147483647 := by
  fin_cases r <;> fin_cases j <;>
    simp [aspis_statement.poseidon2.EXTERNAL_INITIAL,arrayAt,Array.make,Array.from_val]

/-- Each literal source final constant is in the named arithmetic domain. -/
theorem state_final_constant_bound (r : Fin 4) (j : Fin 16) :
    (arrayAt (arrayAt aspis_statement.poseidon2.EXTERNAL_FINAL r) j).val < 2147483647 := by
  fin_cases r <;> fin_cases j <;>
    simp [aspis_statement.poseidon2.EXTERNAL_FINAL,arrayAt,Array.make,Array.from_val]

/-- Literal source initial constants equal the unchanged model transcription. -/
theorem state_initial_constant_model (r : Fin 4) (j : Fin 16) :
    ((arrayAt (arrayAt aspis_statement.poseidon2.EXTERNAL_INITIAL r) j).val : QM31Exact) =
      R0P.poseidonExternalInitial r j := by
  fin_cases r <;> fin_cases j <;>
    simp [aspis_statement.poseidon2.EXTERNAL_INITIAL,arrayAt,Array.make,Array.from_val,
      R0P.poseidonExternalInitial]

/-- Literal source final constants equal the unchanged model transcription. -/
theorem state_final_constant_model (r : Fin 4) (j : Fin 16) :
    ((arrayAt (arrayAt aspis_statement.poseidon2.EXTERNAL_FINAL r) j).val : QM31Exact) =
      R0P.poseidonExternalFinal r j := by
  fin_cases r <;> fin_cases j <;>
    simp [aspis_statement.poseidon2.EXTERNAL_FINAL,arrayAt,Array.make,Array.from_val,
      R0P.poseidonExternalFinal]

/-- Each literal source internal constant is canonical. -/
theorem state_internal_constant_bound (r : Fin 14) :
    (arrayAt aspis_statement.poseidon2.INTERNAL r).val < 2147483647 := by
  fin_cases r <;> simp [aspis_statement.poseidon2.INTERNAL,arrayAt,Array.make,Array.from_val]

/-- Literal source internal constants equal the unchanged model transcription. -/
theorem state_internal_constant_model (r : Fin 14) :
    ((arrayAt aspis_statement.poseidon2.INTERNAL r).val : QM31Exact) = R0P.poseidonInternalConstants r := by
  fin_cases r <;> simp [aspis_statement.poseidon2.INTERNAL,arrayAt,Array.make,Array.from_val,
    R0P.poseidonInternalConstants]

#print axioms state_internal_constant_bound
#print axioms state_internal_constant_model
#print axioms state_initial_constant_bound
#print axioms state_final_constant_bound
#print axioms state_initial_constant_model
#print axioms state_final_constant_model
end AspisRefine.Semantic
