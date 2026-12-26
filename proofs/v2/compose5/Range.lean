import compose5.Buffer
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2 AspisV2.r1_pool_adapter_w24
open AspisV2.aspis_statement.pool_v1.f5w24_types
open V2.Funds10.Sample alloc.vec


theorem range_tail {n m : Usize} {x y : Slice U8} {p : List U8}
    (bound : n ≤ m) (size : x.val.length = m.val)
    (first : p.length = n.val) (data : x.val = p ++ y.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      x { start := n, «end» := m } = .ok y := by
  have le : m.val ≤ x.length := size.ge
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index
  simp only [le,bound,true_and,↓reduceIte]
  apply congrArg Result.ok
  apply (Slice.eq_iff _ _).mpr
  rw [Slice.from_val,List.slice,← size,data,← first,List.drop_left,
    List.length_append,Nat.add_sub_cancel_left,List.take_length]

theorem sizeOfArray {n : Usize} (x : Array U8 n) : x.to_slice.len = n := by
  apply UScalar.val_eq_imp
  rw [Slice.len_val]
  change x.to_slice.val.length = _
  rw [Array.val_to_slice,Array.property]

theorem array316 (x : Array U8 316#usize) :
    core.array.TryFromSharedArraySlice.try_from 316#usize x.to_slice = .ok (.Ok x) := by
  unfold core.array.TryFromSharedArraySlice.try_from
  simp only [Array.val_to_slice,sizeOfArray,↓reduceDIte]
  apply congrArg Result.ok
  apply congrArg core.result.Result.Ok
  apply (Array.eq_iff _ _).mpr
  rw [Array.from_val]
#print axioms range_tail
end V2.Compose.Step3.Capture
