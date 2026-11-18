import AspisPoolHashField1

/-! Small constant-array decisions; no round or permutation is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash1
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11

theorem initial_constants :
    ∀ c ∈ aspis_statement.poseidon2.EXTERNAL_INITIAL.val, CanonicalWords11 c := by
  unfold aspis_statement.poseidon2.EXTERNAL_INITIAL CanonicalWords11
  decide

theorem final_constants :
    ∀ c ∈ aspis_statement.poseidon2.EXTERNAL_FINAL.val, CanonicalWords11 c := by
  unfold aspis_statement.poseidon2.EXTERNAL_FINAL CanonicalWords11
  decide

theorem internal_constants : CanonicalWords11 aspis_statement.poseidon2.INTERNAL := by
  unfold aspis_statement.poseidon2.INTERNAL CanonicalWords11
  decide

theorem shifts_bound :
    ∀ s ∈ aspis_statement.poseidon2.INTERNAL_SHIFTS.val, s.val ≤ 16 := by
  unfold aspis_statement.poseidon2.INTERNAL_SHIFTS
  decide

#print axioms initial_constants
#print axioms final_constants
#print axioms internal_constants
#print axioms shifts_bound
end AspisRefine.PoolHash1
end
