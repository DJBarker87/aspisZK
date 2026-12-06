import I3PackSliceReadback
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

#print Array.from_slice
#print List.setSlice!

theorem pack_padding_four (values : Slice aspis_core.field.QM31) (hl : values.val.length=4)
    (initial : Array aspis_core.field.QM31 4#usize) (s copied : Slice aspis_core.field.QM31)
    (back : Slice aspis_core.field.QM31 → Array aspis_core.field.QM31 4#usize)
    (indexed : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.QM31)) initial
      {«end»:=4#usize}=ok (s,back))
    (copy : core.slice.Slice.copy_from_slice aspis_core.field.QM31.Insts.CoreMarkerCopy s values=ok copied) :
    (back copied).val=values.val := by
  unfold core.slice.Slice.copy_from_slice at copy
  split at copy
  · cases Result.ok_injective copy
    simp only [core.array.Array.index_mut,core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at indexed
    split at indexed
    · simp only [Bind.bind,bind_ok] at indexed
      cases Result.ok_injective indexed
      simp [Array.from_slice,Array.to_slice,Slice.from_val,List.setSlice!,hl,Array.property]
    · simp at indexed
  · simp at copy

#print axioms pack_padding_four
end I3
