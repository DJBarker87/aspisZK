import AspisPoolHashField1

/-! One lazy four-word matrix block, with symbolic input words. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash1
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11

@[step] theorem mat4_spec (a b c d : U32)
    (ha : Canon a) (hb : Canon b) (hc : Canon c) (hd : Canon d) :
    aspis_statement.poseidon2.mat4_lazy_values a b c d ⦃ CanonicalWords11 ⦄ := by
  unfold aspis_statement.poseidon2.mat4_lazy_values
  step*
  intro x hx
  change x ∈ [m, m1, m2, m3] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

#print axioms mat4_spec
end AspisRefine.PoolHash1
end
