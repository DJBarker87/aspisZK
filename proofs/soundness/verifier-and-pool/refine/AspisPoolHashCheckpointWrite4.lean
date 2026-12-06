import AspisPoolHashSequenceStep4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix18 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts
attribute [local irreducible] checkpointHead4 digestEncoderBytes

theorem checkpoint_put_next4 (c : Checkpoint18) (i : Fin 8) :
    sequencePut4 (checkpointPartial4 c i.val (by omega)) i.val c.lane_sequences[i.val]! =
      checkpointPartial4 c (i.val+1) (by omega) := by
  fin_cases i <;> apply Aeneas.Std.Array.ext <;>
    simp [-List.reduceReplicate,sequencePut4,checkpointPartial4,Array.make_val,
      sequenceBytes4,List.setSlice!,List.take_append,List.drop_append,List.take_take,List.append_assoc,
      checkpoint_head_length4,List.take_of_length_le]

theorem checkpoint_write_loop4 (c : Checkpoint18) (i : Usize) (hi : i.val ≤ 8) :
    encode_pool_v1_pair_forest_checkpoint_v1_loop c.lane_sequences (checkpointPartial4 c i.val hi) i =
      .ok (checkpointImage4 c) := by
  by_cases small : i.val < 8
  · have next := (sequence_indices4 i small).2.2.2
    unfold encode_pool_v1_pair_forest_checkpoint_v1_loop
    rw [loop.eq_1]
    try dsimp only
    rw [checkpoint_write_cell4 _ _ i small,bind_ok]
    try dsimp only
    rw [checkpoint_put_next4 c ⟨i.val,small⟩]
    change encode_pool_v1_pair_forest_checkpoint_v1_loop c.lane_sequences
      (checkpointPartial4 c (i.val+1) (by omega)) (Usize.wrapping_add i 1#usize) = _
    have rest := checkpoint_write_loop4 c (Usize.wrapping_add i 1#usize) (by omega)
    simpa only [next] using rest
  · have equal : i.val = 8 := by omega
    unfold encode_pool_v1_pair_forest_checkpoint_v1_loop
    rw [loop.eq_1]
    try dsimp only
    simp only [encode_pool_v1_pair_forest_checkpoint_v1_loop.body,POOL_V1_PAIR_FOREST_LANE_COUNT,
      show ¬i < 8#usize from by scalar_tac,ite_false,bind_ok,equal,checkpointImage4]
termination_by 8-i.val
decreasing_by
  have := (sequence_indices4 i small).2.2.2
  omega

#print axioms checkpoint_put_next4
#print axioms checkpoint_write_loop4
end AspisRefine.PoolHash4
end
