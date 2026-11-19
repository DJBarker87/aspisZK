import AspisPoolHashLoopRewrite3

/-! A local adapter from a checked permutation cell to tree-parent bytes.
No hash is identified with a mathematical permutation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2

def compressionInput3 (left right : Digest12) : State :=
  Aeneas.Std.Array.set (Array.make 16#usize (left.val++right.val) (by simp)) (index3 15 (by decide))
    (modWord3 ((right.val[7]'(by simp)).val+aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val))

def firstDigest3 (state : State) : Digest12 := Array.make 8#usize
  [state.val[0]'(by simp),state.val[1]'(by simp),state.val[2]'(by simp),state.val[3]'(by simp),
    state.val[4]'(by simp),state.val[5]'(by simp),state.val[6]'(by simp),state.val[7]'(by simp)]

@[local step] theorem permutation_cell3 (input out : State)
    (cell : aspis_statement.poseidon2.permute_optimized_untraced input = .ok out) :
    aspis_statement.poseidon2.permute_optimized_untraced input ⦃ fun ret => ret = out ⦄ := by
  rw [cell,spec_ok]

@[local step] theorem add_word_step3 (x y : U32) (hx : Canon x) (hy : Canon y) :
    aspis_core.field.M31.add x y ⦃ fun z => z = modWord3 (x.val+y.val) ⦄ := by
  rw [add_returns3 x y hx hy,spec_ok]

attribute [local step] numeric_get3 linear_put_exact3

theorem compression_from_cell3 (left right : Digest12) (out : State)
    (hl : CanonicalWords11 left) (hr : CanonicalWords11 right)
    (cell : aspis_statement.poseidon2.permute_optimized_untraced (compressionInput3 left right) = .ok out) :
    aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok (firstDigest3 out) := by
  have sub : Usize.wrapping_sub (16#usize) (1#usize) = index3 15 (by decide) := by
    apply UScalar.eq_of_val_eq
    rw [small_sub _ _ (by scalar_tac)]
    simp only [UScalar.ofNatCore_val_eq,index_val3]
  have tweak : Canon aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK := by
    unfold aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
    decide
  have hs : aspis_statement.poseidon2.merkle_node_compress_v3 left right ⦃ fun r => r = firstDigest3 out ⦄ := by
    unfold aspis_statement.poseidon2.merkle_node_compress_v3
      aspis_statement.poseidon2.DIGEST_ELEMS aspis_statement.poseidon2.POSEIDON2_WIDTH
    step*
    all_goals try ((first | rw [i_post] | rw [i1_post]); rw [sub]; scalar_tac)
    all_goals trace_state
  obtain ⟨_,he,rfl⟩ := spec_result hs
  simpa only [aspis_statement.pool_v1.format.pool_v1_tree_parent] using he

#print axioms permutation_cell3
#print axioms add_word_step3
#print axioms compression_from_cell3
end AspisRefine.PoolHash3
end
