import AspisPoolHashSequenceStep4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix18 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts
attribute [local irreducible] checkpointImage4

theorem checkpoint_read_range4 (c : Checkpoint18) (i : Usize) (hi : i.val < 8) :
    rangeSlice2 (Array.to_slice (checkpointImage4 c))
      (Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i))
      (Usize.wrapping_add (Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i)) 8#usize) =
      .ok (Array.to_slice (core.num.U64.to_le_bytes c.lane_sequences[i.val]!)) := by
  obtain ⟨mul,start,stop,next⟩ := sequence_indices4 i hi
  have len : (checkpointImage4 c).val.length = 192 := by simp
  have guard :
      Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i) ≤
        Usize.wrapping_add (Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i)) 8#usize ∧
      (Usize.wrapping_add (Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i)) 8#usize).val ≤ 192 := by
    simp only [UScalar.le_equiv,start,stop]
    omega
  simp only [rangeSlice2,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Array.to_slice,Slice.length,Slice.from_val,len,guard,UScalar.le_equiv,start,stop,
    show 120+8*i.val ≤ 192 from by omega,and_true,true_and,ite_true]
  apply congrArg Result.ok
  apply Slice.ext
  simpa only [Slice.from_val] using checkpoint_sequence_range4 c ⟨i.val,hi⟩

theorem checkpoint_read_cell4 (c : Checkpoint18) (state : Array U64 8#usize) (i : Usize) (hi : i.val < 8) :
    lane_sequences_at_loop.body (Array.to_slice (checkpointImage4 c)) 112#usize state i =
      .ok (.cont (Aeneas.Std.Array.set state i c.lane_sequences[i.val]!,Usize.wrapping_add i 1#usize)) := by
  have update : Array.update state i c.lane_sequences[i.val]! = .ok (Aeneas.Std.Array.set state i c.lane_sequences[i.val]!) := by
    simp [Array.update,hi]
    rfl
  unfold lane_sequences_at_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
  simp only [show i < 8#usize from by scalar_tac,ite_true,lift,bind_ok,checkpoint_read_range4 c i hi,
    copy_array_slice10,core.result.Result.unwrap,u64_bytes_roundtrip,update]

#print axioms checkpoint_read_range4
#print axioms checkpoint_read_cell4
end AspisRefine.PoolHash4
end
