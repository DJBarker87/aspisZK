import AspisV2Codec35

/-! Round 35. A linear segment-read lemma for byte images: reading the range [|A|, |A|+M) of an image whose bytes
are A ++ x ++ B returns exactly x. Used instead of normalising take/drop over a long concatenation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix35
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.PoolHash2

theorem range_seg35 {N M : Usize} (img : Array U8 N) (A B : List U8) (x : Array U8 M)
    (hval : img.val = A ++ x.val ++ B) (i j : Usize)
    (hi : i.val = A.length) (hj : j.val = A.length + M.val) :
    rangeSlice2 (Array.to_slice img) i j = .ok (Array.to_slice x) := by
  have len : img.val.length = N.val := img.property
  have xlen : x.val.length = M.val := x.property
  have guard : i ≤ j ∧ j.val ≤ img.val.length := by
    have total : img.val.length = A.length + M.val + B.length := by rw [hval]; simp [xlen]; omega
    refine ⟨by simp only [UScalar.le_equiv]; omega, ?_⟩
    omega
  simp only [rangeSlice2,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Array.to_slice,Slice.length,Slice.from_val,guard,and_self,ite_true]
  apply congrArg Result.ok
  apply Slice.ext
  simp only [Slice.from_val,List.slice,hval,hi,hj]
  have e1 : (A ++ x.val ++ B).drop A.length = x.val ++ B := by simp [List.append_assoc]
  have e2 : A.length + M.val - A.length = x.val.length := by omega
  rw [e1,e2]
  simp [List.take_left']

#print axioms range_seg35
end AspisRefine.BorrowFix35
end
