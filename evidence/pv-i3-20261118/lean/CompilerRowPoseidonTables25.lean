import CompilerRowPoseidonEntry25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The writer's round-constant tables are the tables the verifier's Poseidon formulas read. -/
theorem external_initial_agree25 :
    aspis_r0_poseidon_copy.EXTERNAL_INITIAL = aspis_statement.poseidon2.EXTERNAL_INITIAL := by
  first
  | rfl
  | (unfold aspis_r0_poseidon_copy.EXTERNAL_INITIAL aspis_statement.poseidon2.EXTERNAL_INITIAL; rfl)

theorem external_final_agree25 :
    aspis_r0_poseidon_copy.EXTERNAL_FINAL = aspis_statement.poseidon2.EXTERNAL_FINAL := by
  first
  | rfl
  | (unfold aspis_r0_poseidon_copy.EXTERNAL_FINAL aspis_statement.poseidon2.EXTERNAL_FINAL; rfl)

theorem internal_agree25 :
    aspis_r0_poseidon_copy.INTERNAL = aspis_statement.poseidon2.INTERNAL := by
  first
  | rfl
  | (unfold aspis_r0_poseidon_copy.INTERNAL aspis_statement.poseidon2.INTERNAL; rfl)

theorem shifts_agree25 : ∀ k, k < 15 →
    (aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[k]!).val =
      (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | decide
    | (simp [aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS,
        aspis_r0_poseidon_copy.INTERNAL_SHIFTS, Array.getElem!_Nat_eq])
    | (unfold aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS
        aspis_r0_poseidon_copy.INTERNAL_SHIFTS; decide)

end I2
