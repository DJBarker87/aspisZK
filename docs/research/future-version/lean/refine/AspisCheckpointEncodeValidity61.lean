import AspisPoolHashCheckpointEncode4

/-! Necessary binding checks on successful checkpoint encoding. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix61
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix18 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_encode_bindings61 (c : Checkpoint18) (image : Array U8 192#usize)
    (h : encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok image)) :
    NonzeroBytes18 c.master ∧ NonzeroBytes18 c.deployment_domain := by
  have hm : NonzeroBytes18 c.master := by
    intro hz
    have eq0 : c.master = Array.repeat 32#usize (0#u8) := by
      apply Aeneas.Std.Array.ext
      simpa [Array.repeat] using hz
    rw [encode_pool_v1_pair_forest_checkpoint_v1] at h
    simp only [eq0, byte_array_eq3, Array.repeat_val,
      decide_true, bind_ok, ite_true] at h
    cases Result.ok_injective h
  have hd : NonzeroBytes18 c.deployment_domain := by
    intro hz
    have eq0 : c.deployment_domain = Array.repeat 32#usize (0#u8) := by
      apply Aeneas.Std.Array.ext
      simpa [Array.repeat] using hz
    rw [encode_pool_v1_pair_forest_checkpoint_v1] at h
    simp only [nonzero_compare3 _ hm, bind_ok, Bool.false_eq_true, ite_false,
      eq0, byte_array_eq3, Array.repeat_val, decide_true, ite_true] at h
    cases Result.ok_injective h
  exact ⟨hm,hd⟩

#print axioms checkpoint_encode_bindings61
end AspisRefine.BorrowFix61
end
