import ColumnRead
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem column_slice_read (flat : Array U32 16384#usize) (i : Usize) (s : Slice U32)
    (hi : i.val < 16)
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U32)) flat
      { start := Usize.wrapping_mul i 1024#usize,
        «end» := Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 1024#usize } = ok s) :
    s.val.length = 1024 ∧ ∀ r, r < 1024 → s.val[r]! = flat[i.val * 1024 + r]! := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · cases Result.ok_injective h
    simp only [Array.to_slice, Slice.from_val]
    have hs := I1.usize_small_mul1024 i (by omega)
    have hi1 := I1.usize_small_succ i (by omega)
    have he1 := I1.usize_small_mul1024 (Usize.wrapping_add i 1#usize) (by rw [hi1]; omega)
    constructor
    · simp only [List.slice_length, Array.length_eq, hs, he1, hi1]
      change min (16384 - i.val * 1024) ((i.val + 1) * 1024 - i.val * 1024) = 1024
      omega
    · intro r hr
      rw [List.getElem!_slice _ _ _ _ (by
        simp only [Array.length_eq, hs, he1, hi1]
        change (i.val + 1) * 1024 ≤ 16384 ∧ i.val * 1024 + r < (i.val + 1) * 1024
        omega)]
      simpa only [hs, Array.getElem!_Nat_eq]
  · simp at h

/-- Shared physical column transport. This theorem is independent of link families. -/
theorem columns_read flat bank
    (h : columns flat = ok bank) :
    ∀ c, c < 16 → ∀ r, r < 1024 →
      (bank[c]!).val[r]! = flat[c * 1024 + r]! := by
  apply from_fn_indexed 16#usize
    columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
    (fun c v => ∀ r, r < 1024 → v.val[r]! = flat[c * 1024 + r]!)
    (fun a => a = flat) flat bank rfl ?_ h
  intro a i v a' ha hi hh
  subst a
  simp only [columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31,
    columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut,
    lift, bind_ok] at hh
  obtain ⟨s, hs, hh⟩ := I1.bind_returns _ _ _ hh
  have reads := column_slice_read flat i s (by simpa using hi) hs
  obtain ⟨col, hl, hh⟩ := I1.bind_returns _ _ _ hh
  have cl := column_loop_read s _ col 0#usize (by omega) (by simp)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) hl
  cases Result.ok_injective hh
  refine ⟨?_, rfl⟩
  intro r hr
  rw [cl]
  exact reads.2 r hr

#print axioms columns_read
end I2
