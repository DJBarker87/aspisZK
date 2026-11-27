import AspisPoolHashCheckpointParts4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix18 AspisRefine.PoolHash2 AspisRefine.PoolHash3

theorem checkpoint_tail4 (c : Checkpoint18) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (Array.to_slice (checkpointImage4 c)) {start := 176#usize} = .ok (Array.to_slice (zeroBytes3 16#usize)) := by
  simp [-List.reduceReplicate,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice,Slice.length,Slice.eq_iff,Array.repeat,checkpoint_layout4,
    checkpoint_head_length4,sequence_bytes_length4,List.drop_append]

#print axioms checkpoint_tail4
end AspisRefine.PoolHash4
end
