import I3SelectorExpandLoop
import I3ArraySlice
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

theorem selector_slice_high (point : Array aspis_core.field.QM31 10#usize) (s : Slice aspis_core.field.QM31)
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.QM31)) point {«end»:=6#usize}=ok s) :
    s.val=point.val.take 6 := by
  simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · cases Result.ok_injective h
    simp [Array.to_slice,Slice.from_val,List.slice]
  · simp at h

theorem selector_slice_low (point : Array aspis_core.field.QM31 10#usize) (s : Slice aspis_core.field.QM31)
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice aspis_core.field.QM31)) point {start:=6#usize}=ok s) :
    s.val=point.val.drop 6 := by
  simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases Result.ok_injective h
    simp [Array.to_slice,Slice.from_val,List.slice]
  · simp at h

#print axioms selector_slice_high
#print axioms selector_slice_low
end I3
