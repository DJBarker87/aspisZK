import ColumnLoop
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem usize_small_mul1024 (i : Usize) (hi : i.val ≤ 16) :
    (Usize.wrapping_mul i 1024#usize).val = i.val * 1024 := by
  rw [Usize.wrapping_mul_val_eq]
  have hsize : 65537 < UScalar.size .Usize := by
    simp only [UScalar.size, UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    omega
  have hconst : (1024#usize).val = 1024 := by simp
  rw [hconst]
  exact Nat.mod_eq_of_lt (by omega)

theorem column_slice_return (flat : Array U32 16384#usize) (i : Usize) (s : Slice U32)
    (hf : CanonArray flat) (hi : i.val < 16)
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U32)) flat
      { start := Usize.wrapping_mul i 1024#usize,
        «end» := Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 1024#usize } = ok s) :
    s.val.length = 1024 ∧ ∀ x ∈ s.val, CanonM x := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · have he := Result.ok_injective h
    rw [← he]
    simp only [Array.to_slice, Slice.from_val]
    have hs := usize_small_mul1024 i (by omega)
    have hi1 := usize_small_succ i (by omega)
    have he1 := usize_small_mul1024 (Usize.wrapping_add i 1#usize) (by rw [hi1]; omega)
    have hn : (16384#usize).val = 16384 := by simp
    constructor
    · simp only [List.slice_length, Array.length_eq, hs, he1, hi1, hn]
      omega
    · intro x hx
      apply hf x
      exact List.mem_of_mem_drop (List.mem_of_mem_take (by simpa only [List.slice] using hx))
  · simp at h

theorem columns_closed : ColumnsClosure := by
  intro flat bank hf h
  apply std_from_fn_bounded _ _ _ _
    (fun v : alloc.vec.Vec U32 => v.val.length = 1024 ∧ ∀ x ∈ v.val, CanonM x)
    CanonArray _ _ hf ?_ h
  intro c i v c' hc hi hh
  simp only [columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31,
    columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut,
    lift, bind_ok] at hh
  obtain ⟨s, hs, hh⟩ := bind_returns _ _ _ hh
  have cs := column_slice_return _ _ _ hc (by simpa using hi) hs
  obtain ⟨col, hl, hh⟩ := bind_returns _ _ _ hh
  have cl := column_loop_return _ _ _ _ cs.2 (by omega)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) (by simp) hl
  cases Result.ok_injective hh
  exact ⟨⟨by simpa [cs.1] using cl.1, cl.2⟩, hc⟩

#print axioms column_slice_return
#print axioms columns_closed
end I1
