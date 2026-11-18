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
  unfold aspis_statement.poseidon2.merkle_node_compress_v3
  unfold aspis_statement.poseidon2.DIGEST_ELEMS aspis_statement.poseidon2.POSEIDON2_WIDTH
  step*
  all_goals first
    | (change ∀ x ∈ _, Canon x
       rw [s3_post2,s_post2,s5_post,s4_post,s2_post,s1_post]
       exact canon_setSlice _ _ _ (canon_setSlice _ _ _ zero hl) hr)
    | (simp_all only [Usize.wrapping_sub_val_eq, UScalar.ofNatCore_val_eq]; scalar_tac)
    | (intro x hx
       simp only [Array.make,List.mem_cons,List.mem_singleton] at hx
       rcases hx with h | h | h | h | h | h | h | h <;> subst x <;> assumption)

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
