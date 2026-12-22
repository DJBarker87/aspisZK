import compose6.Sizes
open Aeneas Aeneas.Std
namespace V2.Compose.Codec

theorem laneNumber : lift (core.convert.num.FromUsizeU8.from 3#u8) = .ok 3#usize := by
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  scalar_tac

theorem offset32 (x : Usize) (y : U32) (h : x.val = y.val) :
    lift (UScalar.cast .U32 x) = .ok y := by
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  rw [UScalar.cast_val_eq,h,Nat.mod_eq_of_lt y.hBounds]

theorem readRange {n m : Usize} (x : Array U8 n) (i j : Usize) (y : Array U8 m)
    (lo : i ≤ j) (hi : j ≤ n) (h : (x.val.drop i.val).take (j.val-i.val) = y.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      x.to_slice ⟨i,j⟩ = .ok y.to_slice := by
  have bound : j.val ≤ x.to_slice.length := by
    change j.val ≤ x.to_slice.val.length
    rw [Array.val_to_slice,Array.property]
    exact hi
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index
  simp only [lo,bound,true_and,↓reduceIte]
  apply congrArg Result.ok
  apply (Slice.eq_iff _ _).mpr
  rw [Slice.from_val,List.slice,Array.val_to_slice,Array.val_to_slice,h]

#print axioms laneNumber
#print axioms readRange
#print axioms offset32
end V2.Compose.Codec
