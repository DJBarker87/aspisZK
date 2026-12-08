import R2LEffectsPublicAddress

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false

/-- A symbolic fixed-range write. The array and source bytes are arbitrary;
only range validity and equal lengths are needed. -/
theorem copy_array_range_then {B : Type} {n m : Usize} (a : Array U8 n)
    (lo hi : Usize) (src : Array U8 m) (next : Array U8 n → Result B)
    (ordered : lo ≤ hi) (bound : hi ≤ n) (size : m.val = hi.val - lo.val) :
    (do
      let (slice,back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) a { start := lo, «end» := hi }
      let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU8 slice src.to_slice
      next (back copied)) = next (a.setSlice! lo.val src.val) := by
  obtain ⟨⟨slice,back⟩,indexed,contents,length,writeback⟩ := I2.spec_return7 _ _
    (Array.index_mut_SliceIndexRangeUsizeSlice.step a { start := lo, «end» := hi } ordered bound)
  have lens : slice.len = src.to_slice.len := by
    apply UScalar.eq_of_val_eq
    simpa only [Slice.len, Usize.ofNatCore_val_eq, Slice.length, Array.val_to_slice,
      Array.property] using length.trans size.symm
  have copied : core.slice.Slice.copy_from_slice core.marker.CopyU8 slice src.to_slice =
      ok src.to_slice := by simp only [core.slice.Slice.copy_from_slice,lens,ite_true]
  have written : back src.to_slice = a.setSlice! lo.val src.val := by
    apply Aeneas.Std.Array.ext
    simpa only [Array.setSlice!_val,Array.val_to_slice] using writeback src.to_slice
  simp only [indexed,bind_tc_eq,bind_ok]
  simp only [Aeneas.Std.uncurry,copied,bind_ok,written]

end PTOP.R2L
end
