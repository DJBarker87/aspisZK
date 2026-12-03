import R2LEffectsTapeShape

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Ordinary array/slice back function preserves an exact-size replacement. -/
theorem array_back_slice {n : Usize} (old replacement : Array U8 n) :
    (Array.to_slice_mut old).2 replacement.to_slice = replacement := by
  apply Aeneas.Std.Array.ext
  simp [Array.to_slice_mut, Array.from_slice, Array.to_slice]

theorem copy_equal_array_slices {n : Usize} (old replacement : Array U8 n) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 old.to_slice replacement.to_slice =
      ok replacement.to_slice := by
  simp [core.slice.Slice.copy_from_slice, Array.to_slice, Slice.len]

theorem sourcePair_index_first (root salt : State) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (sourcePair root salt)
      { «end» := 32#usize } = ok (sourceState root).to_slice := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · apply congrArg ok
    apply Aeneas.Std.Slice.ext
    simpa [Array.to_slice, Slice.from_val, List.slice] using sourcePair_first root salt
  · rename_i h
    exfalso
    apply h
    simp [UScalar.le_equiv, Slice.length, Array.to_slice]

theorem sourcePair_index_second (root salt : State) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) (sourcePair root salt)
      { start := 32#usize } = ok (sourceState salt).to_slice := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  split
  · apply congrArg ok
    apply Aeneas.Std.Slice.ext
    simpa [Slice.drop, Array.to_slice, Slice.from_val] using sourcePair_second root salt
  · rename_i h
    exfalso
    apply h
    simp [Slice.length, Array.to_slice]

#print axioms array_back_slice
#print axioms copy_equal_array_slices
#print axioms sourcePair_index_first
#print axioms sourcePair_index_second
end PTOP.R2L
end
