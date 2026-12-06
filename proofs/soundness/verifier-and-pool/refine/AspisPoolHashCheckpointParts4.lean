import AspisPoolHashCheckpointRead4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix18 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts

 theorem checkpoint_layout4 (c : Checkpoint18) :
    (checkpointImage4 c).val = checkpointHead4 c ++ sequenceBytes4 c.lane_sequences ++ List.replicate 16 0#u8 := by
  simp [-List.reduceReplicate,checkpointImage4,checkpointPartial4,Array.make_val,
    List.take_of_length_le (by rw [sequence_bytes_length4] : (sequenceBytes4 c.lane_sequences).length ≤ 64)]

theorem checkpoint_parts4 (c : Checkpoint18) :
    let bytes := Array.to_slice (checkpointImage4 c)
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC) ∧
    Slice.index_usize bytes 4#usize = .ok 2#u8 ∧
    Slice.index_usize bytes 5#usize = .ok 8#u8 ∧
    Slice.index_usize bytes 6#usize = .ok 1#u8 ∧
    Slice.index_usize bytes 7#usize = .ok c.bump ∧
    rangeSlice2 bytes 176#usize 192#usize = .ok (Array.to_slice (zeroBytes3 16#usize)) ∧
    rangeSlice2 bytes 8#usize 40#usize = .ok (Array.to_slice c.master) ∧
    rangeSlice2 bytes 40#usize 72#usize = .ok (Array.to_slice c.deployment_domain) ∧
    rangeSlice2 bytes 72#usize 80#usize = .ok (Array.to_slice (core.num.U64.to_le_bytes c.checkpoint_sequence)) ∧
    rangeSlice2 bytes 80#usize 112#usize = .ok (Array.to_slice (digestEncoderBytes c.global_root)) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.index_usize,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,
    checkpoint_layout4,checkpointHead4,sequence_bytes_length4,
    List.take_append,List.drop_append,List.take_take,List.append_assoc,
    POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC,List.take_of_length_le]

#print axioms checkpoint_layout4
#print axioms checkpoint_parts4
end AspisRefine.PoolHash4
end
