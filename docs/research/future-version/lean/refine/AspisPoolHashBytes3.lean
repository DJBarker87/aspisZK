import AspisPoolHashPageWire3

/-! Shape lemmas for byte equality and a symbolic zero suffix. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash2 AspisRefine.PoolHash1
attribute [local instance] Classical.propDecidable

 theorem byte_slice_eq3 (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b =
      .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (by intro x y; simp)
  obtain ⟨out,he,hp⟩ := spec_result hs
  rw [he]
  cases out <;> simp_all

 theorem byte_array_eq3 {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      .ok (decide (a.val = b.val)) := by
  have hs := byte_slice_eq3 (Array.to_slice a) (Array.to_slice b)
  simpa only [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice,Slice.eq_iff,Slice.length,Array.length,Slice.from,Slice.val,
    Data.ListN.ListN.from_to_inverse] using hs

 theorem page_zero3 (n : Usize) :
    history.page_bytes_are_zero (Array.to_slice (zeroBytes3 n)) = .ok true := by
  have len : Slice.len (Array.to_slice (zeroBytes3 n)) = n := array_len12 _
  by_cases hz : n = 0#usize
  · subst n
    simp [history.page_bytes_are_zero,core.slice.Slice.is_empty,zeroBytes3,Array.repeat,Array.to_slice]
  · have hn : 0 < n.val := by
      have ne : n.val ≠ 0 := by intro h; apply hz; apply UScalar.eq_of_val_eq; simpa using h
      omega
    have index : Slice.index_usize (Array.to_slice (zeroBytes3 n)) (0#usize) = .ok (0#u8) := by
      simp [-List.reduceReplicate,Slice.index_usize,Array.to_slice,Array.repeat,hn]
    have sub : (Usize.wrapping_sub n (1#usize)).val = n.val - 1 := small_sub12 _ _ (by scalar_tac)
    have slices :
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.to_slice (zeroBytes3 n)) {«end» := Usize.wrapping_sub n (1#usize)} =
        .ok (Slice.from (List.replicate (n.val-1) (0#u8)) (by simp; have := n.hBounds; scalar_tac)) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        (Array.to_slice (zeroBytes3 n)) {start := 1#usize} =
        .ok (Slice.from (List.replicate (n.val-1) (0#u8)) (by simp; have := n.hBounds; scalar_tac)) := by
      apply And.intro
      all_goals simp [-List.reduceReplicate,core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeToUsizeSlice.index,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index,Array.to_slice,Array.repeat,
        Slice.eq_iff,sub,show n.val - 1 ≤ n.val from by omega,show 1 ≤ n.val from hn]
    have nonempty : (Array.to_slice (zeroBytes3 n)).length ≠ 0 := by
      simpa only [Slice.length,Array.length_to_slice] using (show n.val ≠ 0 from by omega)
    unfold history.page_bytes_are_zero
    simp only [core.slice.Slice.is_empty,nonempty,len,decide_false,bind_ok,index,
      ite_true,lift,slices.1,slices.2,byte_slice_eq3,decide_true,Bool.false_eq_true,ite_false]

#print axioms byte_slice_eq3
#print axioms byte_array_eq3
#print axioms page_zero3
end AspisRefine.PoolHash3
end
