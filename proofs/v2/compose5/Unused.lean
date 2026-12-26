import compose5.Words
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample V2.Compose.Step3.Pool

open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open V2.Refine.Iff.Fixture
open core.slice.index

theorem readCopy {n : Usize} (x : Array U8 n) :
    core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 x.to_slice = .ok (.Ok x) := by
  unfold core.array.TryFromArrayCopySlice.try_from
  rw [dite_eq_left (by change x.to_slice.val.length = _; rw [Array.val_to_slice, x.property])]
  apply congrArg Result.ok
  apply congrArg core.result.Result.Ok
  apply (Array.eq_iff _ _).mpr
  rw [Array.from_val,Array.val_to_slice]

theorem readShared {n : Usize} (x : Array U8 n) :
    core.array.TryFromSharedArraySlice.try_from n x.to_slice = .ok (.Ok x) := by
  unfold core.array.TryFromSharedArraySlice.try_from
  simp only [Array.val_to_slice,sizeOfArray,↓reduceDIte]
  apply congrArg Result.ok
  apply congrArg core.result.Result.Ok
  apply (Array.eq_iff _ _).mpr
  rw [Array.from_val]

theorem fromOffset {n i : Usize} {d : Array U8 n} {x : Slice U8} (lt : i ≤ n)
    (data : d.val.drop i.val = x.val) : rest d.to_slice i = .ok x := by
  unfold rest core.slice.index.Slice.index SliceIndexRangeFromUsizeSlice SliceIndexRangeFromUsizeSlice.index
  have le : i.val ≤ d.to_slice.length := by
    change i.val ≤ d.to_slice.val.length
    rw [Array.val_to_slice,Array.property]; exact lt
  simp only [le,↓reduceIte]
  apply congrArg Result.ok
  apply (Slice.eq_iff _ _).mpr
  unfold Slice.drop
  rw [Slice.from_val,Array.val_to_slice,data]

theorem unused : rest data3.to_slice 144#usize = .ok (zeroData 5040#usize) := by
  apply fromOffset (by decide)
  unfold data3 zeroData
  rw [Array.from_val,Array.val_to_slice]
  rw [Array.repeat_val]
  have left {x : Array U8 144#usize} {y : List U8} :
      (x.val ++ y).drop (144#usize).val = y := by
    rw [← x.property,List.drop_left]
  rw [left,UScalar.ofNatCore_val_eq]

theorem clearTail (n m : Usize) (len : n.val = m.val + 1) :
    history.page_bytes_are_zero (zeroData n) = .ok true := by
  have e : core.slice.Slice.is_empty (zeroData n) = .ok false := by
    unfold core.slice.Slice.is_empty
    simp [zeroData,len]
  have idx : (zeroData n).index_usize 0#usize = .ok 0#u8 := by
    unfold Slice.index_usize
    have h : (zeroData n)[0#usize]? = some 0#u8 := by
      change (zeroData n).val[0]? = _
      rw [zeroData,Array.val_to_slice,Array.repeat_val,len,List.replicate_succ]; rfl
    rw [h]
  have first : core.slice.index.Slice.index (SliceIndexRangeToUsizeSlice U8)
      (zeroData n) {«end» := m} = .ok (zeroData m) := by
    apply range_first (rest := [0#u8])
    · rw [zeroData,Array.val_to_slice,Array.property]
    simp only [zeroData,Array.val_to_slice,Array.repeat_val,len]
    exact List.replicate_succ' ..
  have last : rest (zeroData n) 1#usize = .ok (zeroData m) := by
    apply fromOffset (by change 1 ≤ n.val; omega)
    rw [zeroData,Array.val_to_slice,Array.repeat_val,Array.repeat_val,len,List.replicate_succ]
    rfl
  unfold rest at last
  unfold history.page_bytes_are_zero
  simp only [e,bind_ok,Bool.false_eq_true,↓reduceIte,idx,
    show (zeroData n).len = n from sizeOfArray _,lift,sub n 1#usize m len,first,last,sliceEqual]

theorem zeroTail : history.page_bytes_are_zero (zeroData 5040#usize) = .ok true :=
  clearTail _ 5039#usize rfl
#print axioms zeroTail
end V2.Compose.Step3.Capture
