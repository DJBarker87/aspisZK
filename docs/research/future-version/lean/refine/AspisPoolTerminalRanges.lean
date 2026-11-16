import AspisPoolSourceSteps

namespace AspisRefine.Pool
open Aeneas Aeneas.Std

/-- If addition did wrap, its result would be below its first operand. -/
theorem wrapping_add_no_wrap_of_le (x y : Usize)
    (h : x.val ≤ (Usize.wrapping_add x y).val) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  have hx := x.hSize
  have hy := y.hSize
  rw [Usize.wrapping_add_val_eq] at h ⊢
  simp only [UScalar.size_UScalarTyUsize] at h hx hy ⊢
  by_cases hb : x.val + y.val < Usize.size
  · exact Nat.mod_eq_of_lt hb
  · have hs : Usize.size ≤ x.val + y.val := by omega
    have hh : x.val + y.val - Usize.size < Usize.size := by omega
    rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt hh] at h
    omega

/-- A successful actual range read supplies the order bound that rules out
wrapping at the two verify_terminal slice endpoints. -/
theorem range_index_order {α : Type} (s result : Slice α) (start finish : Usize)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α)
      s {start := start, «end» := finish} = .ok result) : start.val ≤ finish.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i hb
    exact hb.1
  · simp at h

theorem successful_range_add_no_wrap {α : Type} (s result : Slice α) (start delta : Usize)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α)
      s {start := start, «end» := Usize.wrapping_add start delta} = .ok result) :
    (Usize.wrapping_add start delta).val = start.val + delta.val :=
  wrapping_add_no_wrap_of_le start delta (range_index_order s result _ _ h)

#print axioms wrapping_add_no_wrap_of_le
#print axioms range_index_order
#print axioms successful_range_add_no_wrap
end AspisRefine.Pool
