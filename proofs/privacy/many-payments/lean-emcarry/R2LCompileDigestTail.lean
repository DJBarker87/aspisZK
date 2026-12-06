import R2LCompileDigestStep

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def DigestTail (digest : Array aspis_core.field.M31 8#usize) (k : Nat) : Prop :=
  ∀ j, k ≤ j → j < 8 → digest[j]! < aspis_core.field.P

/-- Pure core of the loop invariant: one checked word plus the suffix. -/
theorem digest_tail_step (digest : Array aspis_core.field.M31 8#usize)
    (k : Nat) (hk : k < 8) :
    DigestTail digest k ↔ digest[k]! < aspis_core.field.P ∧ DigestTail digest (k+1) := by
  constructor
  · intro h
    exact ⟨h k (Nat.le_refl _) hk, fun j hj h8 => h j (by omega) h8⟩
  · rintro ⟨h, ht⟩ j hj h8
    by_cases he : j = k
    · subst j
      exact h
    · exact ht j (by omega) h8

theorem digest_tail_done (digest : Array aspis_core.field.M31 8#usize)
    (k : Nat) (hk : 8 ≤ k) : DigestTail digest k := by
  intro j hj h8
  omega

#print axioms digest_tail_step
#print axioms digest_tail_done
end PTOP.R2L.Compile
