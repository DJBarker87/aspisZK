import AspisCheckpointEncodeChecks62
import AspisPaymentResultValidation

/-! The emitted root check supplies the canonical-word predicate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix64
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix62
open AspisRefine.Payment.Codecs AspisRefine.Pool

theorem checkpoint_root_canonical64 (c : Checkpoint18) (image : Array U8 192#usize)
    (h : aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok image)) :
    CanonicalWords11 c.global_root := by
  have hc := checkpoint_encode_root_check62 c image h
  have ht := (account_tree_digest_agreement c.global_root).symm.trans
    ((account_digest_agreement c.global_root).symm.trans hc)
  unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical at ht
  obtain ⟨h0, ht⟩ := tree_digest_next c.global_root 0#usize (by scalar_tac) ht
  rw [usize_add_eq 0#usize 1#usize 1#usize (by scalar_tac)] at ht
  obtain ⟨h1, ht⟩ := tree_digest_next c.global_root 1#usize (by scalar_tac) ht
  rw [usize_add_eq 1#usize 1#usize 2#usize (by scalar_tac)] at ht
  obtain ⟨h2, ht⟩ := tree_digest_next c.global_root 2#usize (by scalar_tac) ht
  rw [usize_add_eq 2#usize 1#usize 3#usize (by scalar_tac)] at ht
  obtain ⟨h3, ht⟩ := tree_digest_next c.global_root 3#usize (by scalar_tac) ht
  rw [usize_add_eq 3#usize 1#usize 4#usize (by scalar_tac)] at ht
  obtain ⟨h4, ht⟩ := tree_digest_next c.global_root 4#usize (by scalar_tac) ht
  rw [usize_add_eq 4#usize 1#usize 5#usize (by scalar_tac)] at ht
  obtain ⟨h5, ht⟩ := tree_digest_next c.global_root 5#usize (by scalar_tac) ht
  rw [usize_add_eq 5#usize 1#usize 6#usize (by scalar_tac)] at ht
  obtain ⟨h6, ht⟩ := tree_digest_next c.global_root 6#usize (by scalar_tac) ht
  rw [usize_add_eq 6#usize 1#usize 7#usize (by scalar_tac)] at ht
  obtain ⟨h7, ht⟩ := tree_digest_next c.global_root 7#usize (by scalar_tac) ht

  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have len : c.global_root.val.length = 8 := by simp
  have ilt : i < 8 := by omega
  interval_cases i <;>
    simp_all [AspisX1.aspis_core.field.P, UScalar.lt_equiv, UScalar.ofNatCore_val_eq]

#print axioms checkpoint_root_canonical64
end AspisRefine.BorrowFix64
end
