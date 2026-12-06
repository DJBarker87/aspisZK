import AspisPoolHashPermutation1
import AspisDepositClosedGoals12

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1

 theorem canon_setSlice (xs ys : List U32) (i : Nat)
    (hx : ∀ x ∈ xs, Canon x) (hy : ∀ y ∈ ys, Canon y) :
    ∀ x ∈ xs.setSlice! i ys, Canon x := by
  intro x hm
  simp only [List.setSlice!,List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · exact hx x (List.mem_of_mem_take hm)
  · exact hy x (List.mem_of_mem_take hm)
  · exact hx x (List.mem_of_mem_drop hm)

theorem small_sub (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hy : y.val < UScalar.size .Usize := by simpa only [UScalar.size] using y.hBounds
  have hx : x.val < UScalar.size .Usize := by simpa only [UScalar.size] using x.hBounds
  have he : x.val + (UScalar.size .Usize - y.val) = (x.val - y.val) + UScalar.size .Usize := by omega
  rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

@[step] theorem permutation_step (s : State) (hc : CanonicalWords11 s) :
    aspis_statement.poseidon2.permute_optimized_untraced s ⦃ CanonicalWords11 ⦄ :=
  permutation_spec s hc

 theorem compress_spec (left right : Digest12)
    (hl : CanonicalWords11 left) (hr : CanonicalWords11 right) :
    aspis_statement.poseidon2.merkle_node_compress_v3 left right ⦃ CanonicalWords11 ⦄ := by
  have zero : CanonicalWords11 (Array.repeat 16#usize aspis_core.field.M31.ZERO) := by
    intro x hx
    have h : x = 0#u32 := by simpa [Array.repeat,aspis_core.field.M31.ZERO] using hx
    subst x
    decide
  have tweak : Canon aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK := by
    unfold aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
    decide
  have sub : (Usize.wrapping_sub 16#usize 1#usize).val = 15 := by
    rw [small_sub _ _ (by scalar_tac)]
    scalar_tac
  unfold aspis_statement.poseidon2.merkle_node_compress_v3
  unfold aspis_statement.poseidon2.DIGEST_ELEMS aspis_statement.poseidon2.POSEIDON2_WIDTH
  step*
  all_goals try ((first | rw [i_post] | rw [i1_post]); rw [sub]; scalar_tac)
  case hx =>
    change ∀ x ∈ _, Canon x
    simp only [s3_post2,s_post2,s5_post,s4_post,s2_post,s1_post,Array.to_slice,Slice.from,Slice.val,Data.ListN.ListN.from_to_inverse]
    exact canon_setSlice _ _ _ (canon_setSlice _ _ _ zero (by simpa [CanonicalWords11] using hl)) (by simpa [CanonicalWords11] using hr)
  case hx =>
    change ∀ x ∈ _, Canon x
    simp only [s3_post2,s_post2,s5_post,s4_post,s2_post,s1_post,Array.to_slice,Slice.from,Slice.val,Data.ListN.ListN.from_to_inverse]
    exact canon_setSlice _ _ _ (canon_setSlice _ _ _ zero (by simpa [CanonicalWords11] using hl)) (by simpa [CanonicalWords11] using hr)
  intro x hx
  change x ∈ [_,_,_,_,_,_,_,_] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

 theorem tree_parent_success : TreeParentGoal12 := by
  intro left right hl hr
  exact spec_result (by
    simpa only [aspis_statement.pool_v1.format.pool_v1_tree_parent] using compress_spec left right hl hr)

#print axioms canon_setSlice
#print axioms permutation_step
#print axioms compress_spec
#print axioms tree_parent_success
end AspisRefine.PoolHash2
end
