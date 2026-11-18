import AspisPoolHashPolicy3

/-! Zero scans are proved by decreasing-index invariants, including byte
padding and the eight zero checkpoint sequences. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.pair_forest_accounts

 theorem index_next3 (i n : Usize) (hi : i.val < n.val) :
    (Usize.wrapping_add i (1#usize)).val = i.val+1 := by
  rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt]
  · scalar_tac
  · have := n.hSize
    scalar_tac

@[step] theorem zero_byte_index3 (n i : Usize) (hi : i.val < n.val) :
    Slice.index_usize (Array.to_slice (zeroBytes3 n)) i ⦃ fun out => out = 0#u8 ⦄ := by
  have he : Slice.index_usize (Array.to_slice (zeroBytes3 n)) i = .ok (0#u8) := by
    simp [-List.reduceReplicate,Slice.index_usize,Array.to_slice,Array.repeat,hi]
  rw [he,spec_ok]

 theorem zero_byte_loop3 (n i : Usize) (hi : i.val ≤ n.val) :
    any_nonzero_byte_loop (Array.to_slice (zeroBytes3 n)) i ⦃ fun b => b = false ⦄ := by
  unfold any_nonzero_byte_loop
  apply loop.spec_decr_nat (fun j => n.val-j.val) (fun j => j.val ≤ n.val) (fun b => b = false)
  · intro j hj
    unfold any_nonzero_byte_loop.body
    rw [array_len12]
    step*
    have next : index1.val = j.val+1 := by
      rw [index1_post,index_next3 _ n (by scalar_tac)]
    trace_state
    exact ⟨by scalar_tac,by scalar_tac⟩
  · exact hi

 theorem zero_byte_scan3 (n : Usize) :
    any_nonzero_byte (Array.to_slice (zeroBytes3 n)) = .ok false := by
  obtain ⟨out,he,rfl⟩ := spec_result (zero_byte_loop3 n (0#usize) (by scalar_tac))
  exact he

@[step] theorem pair_capacity3 : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
    ⦃ fun out => out.val = 2^20 ⦄ := by
  unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
  step*

@[step] theorem sequence_index3 (sequences : Array U64 8#usize) (i : Usize)
    (bound : ∀ x ∈ sequences.val, x.val ≤ 2^20) (hi : i.val < 8) :
    Array.index_usize sequences i ⦃ fun out => out.val ≤ 2^20 ⦄ := by
  apply spec_mono (Array.index_usize_spec sequences i (by scalar_tac))
  intro x he
  rw [he]
  apply bound
  exact List.getElem_mem _

 theorem sequences_loop3 (sequences : Array U64 8#usize)
    (bound : ∀ x ∈ sequences.val, x.val ≤ 2^20) (i : Usize) (hi : i.val ≤ 8) :
    any_lane_sequence_above_capacity_loop sequences i ⦃ fun out => out = false ⦄ := by
  unfold any_lane_sequence_above_capacity_loop
  apply loop.spec_decr_nat (fun j => 8-j.val) (fun j => j.val ≤ 8) (fun b => b = false)
  · intro j hj
    unfold any_lane_sequence_above_capacity_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
    step*
    have next : lane1.val = j.val+1 := by
      rw [lane1_post,index_next3 _ (8#usize) (by scalar_tac)]
    trace_state
    exact ⟨by scalar_tac,by scalar_tac⟩
  · exact hi

 theorem sequences_zero3 : any_lane_sequence_above_capacity (Array.repeat (8#usize) (0#u64)) = .ok false := by
  have bound : ∀ x ∈ (Array.repeat (8#usize) (0#u64)).val, x.val ≤ 2^20 := by
    intro x hx
    have e : x = 0#u64 := by simpa [Array.repeat] using hx
    subst x
    scalar_tac
  obtain ⟨out,he,rfl⟩ := spec_result (sequences_loop3 _ bound (0#usize) (by scalar_tac))
  exact he

#print axioms index_next3
#print axioms zero_byte_index3
#print axioms zero_byte_loop3
#print axioms zero_byte_scan3
#print axioms pair_capacity3
#print axioms sequence_index3
#print axioms sequences_loop3
#print axioms sequences_zero3
end AspisRefine.PoolHash3
end
