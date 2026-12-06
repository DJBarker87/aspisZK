import AspisFirstFilledU64

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

def firstBaseVec (a : Array U64 416#usize) : alloc.vec.Vec U64 :=
  alloc.vec.Vec.from a.val (by scalar_tac)

def firstBaseMutBack (raw : alloc.vec.Vec U64)
    (a : core.result.Result (Array U64 416#usize) core.array.TryFromSliceError) : Slice U64 :=
  match a with
  | .Ok a => if h : a.length = raw.slice.length then Slice.from a.val (by scalar_tac) else raw.slice
  | .Err _ => raw.slice

/-- Exact mutable Vec-to-array view and writeback, without allocations. -/
theorem first_base_storage (raw : alloc.vec.Vec U64) (hlen : raw.val.length = 416) :
    let a := Array.from raw.val (by simpa using hlen)
    (do let (s,back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice U64) raw ()
        let (r,back1) ← core.array.TryFromMutArraySlice.try_from 416#usize s
        Result.ok (r,fun r => back (back1 r))) =
      Result.ok (.Ok a,fun r : core.result.Result (Array U64 416#usize) core.array.TryFromSliceError => ⟨firstBaseMutBack raw r⟩) := by
  dsimp only
  have hs : raw.slice.len = 416#usize := by
    apply UScalar.val_eq_imp
    change raw.val.length = 416
    exact hlen
  simp! only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index_mut,bind_tc_eq,pure_tc_eq,bind_ok,
    core.array.TryFromMutArraySlice.try_from,hs,_root_.dite_true]
  apply congrArg Result.ok
  apply Prod.ext
  · rfl
  · funext r
    cases r <;> rfl

/-- Successful writeback retains exactly the newly accumulated array. -/
theorem first_base_storage_back (raw : alloc.vec.Vec U64) (hlen : raw.val.length = 416)
    (a : Array U64 416#usize) :
    (⟨firstBaseMutBack raw (.Ok a)⟩ : alloc.vec.Vec U64) = firstBaseVec a := by
  have hs : a.length = raw.slice.length := by
    change a.val.length = raw.val.length
    simpa only [Array.length_eq,UScalar.ofNatCore_val_eq] using hlen.symm
  simp only [firstBaseMutBack,hs,_root_.dite_true,firstBaseVec]
  rfl

#print axioms first_base_storage
#print axioms first_base_storage_back
end AspisRefine
