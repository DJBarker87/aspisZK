import AspisPoolHashPhases1

/-! Exact round-11 success goal and its zero-state instance. The output is
existential; no digest value is reduced in the kernel. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash1
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11

theorem permutation_spec (state : State) (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.permute_optimized_untraced state ⦃ CanonicalWords11 ⦄ := by
  have bounds := permutation_round_bounds11
  unfold aspis_statement.poseidon2.permute_optimized_untraced
  step*

/-- The exact proposition from the deposit-load frontier, with no premises. -/
theorem permutation_success : PermutationSuccessGoal11 := by
  intro state hc
  exact spec_result (permutation_spec state hc)

def ZeroState1 : State := Array.repeat 16#usize (0#u32)

theorem zero_state_canonical : CanonicalWords11 ZeroState1 := by
  intro x hx
  have equal : x = 0#u32 := by simpa [ZeroState1,Array.repeat] using hx
  subst x
  decide

/-- One successful canonical instance, obtained from the universal theorem. -/
theorem zero_state_success :
    ∃ out : State,
      aspis_statement.poseidon2.permute_optimized_untraced ZeroState1 = .ok out ∧
      CanonicalWords11 out :=
  permutation_success ZeroState1 zero_state_canonical

#print axioms permutation_spec
#print axioms permutation_success
#print axioms zero_state_canonical
#print axioms zero_state_success
end AspisRefine.PoolHash1
end
