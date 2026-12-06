import AspisFirstRightRead

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Every U32 query fits every supported Usize width; no fixed-width axiom. -/
theorem first_right_query_cast (q : U32) : (UScalar.cast .Usize q).val = q.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have hq : q.val < 4294967296 := q.hBounds
  exact lt_of_lt_of_le hq geometry_word_size_lower

/-- Exact physical slot selection by the emitted usize remainder. -/
theorem first_right_slot (q : U32) :
    ∃ r : Usize, UScalar.cast .Usize q % 4#usize = Result.ok r ∧ r.val = q.val%4 := by
  let x := UScalar.cast .Usize q
  let r : Usize := ⟨BitVec.umod x.bv (4#usize).bv⟩
  have hr : x % 4#usize = Result.ok r := by
    change UScalar.rem x 4#usize = _
    simp [UScalar.rem,r]
  refine ⟨r,hr,?_⟩
  have h := Usize.rem_spec x (y := 4#usize) (by decide)
  have hv : r.val = x.val%4 := by
    simpa only [hr,WP.spec_ok,UScalar.ofNatCore_val_eq] using h
  simpa only [x,first_right_query_cast] using hv

/-- Checked full-opening source range, including its increment and two
multiplications. It reads exactly one 832-byte opening. -/
theorem first_right_query_range (openings : Slice U8) (i : Usize) (hi : i.val < 22)
    (hlen : (i.val+1)*832 ≤ openings.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
      ⟨Usize.wrapping_mul i 832#usize,
        Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 832#usize⟩ =
      Result.ok (Parser.byteSlice openings (i.val*832) 832) := by
  have hm : (Usize.wrapping_mul i 832#usize).val = i.val*832 := by
    rw [geometry_small_mul,UScalar.ofNatCore_val_eq]
    change i.val*832 < 4294967296
    omega
  have ha : (Usize.wrapping_add i 1#usize).val = i.val+1 := by
    rw [geometry_small_add,UScalar.ofNatCore_val_eq]
    change i.val+1 < 4294967296
    omega
  have hn : (Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 832#usize).val = (i.val+1)*832 := by
    rw [geometry_small_mul,ha,UScalar.ofNatCore_val_eq]
    rw [ha]
    change (i.val+1)*832 < 4294967296
    omega
  have hle : (Usize.wrapping_mul i 832#usize).val ≤
      (Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 832#usize).val := by
    rw [hm,hn]
    simpa only [Nat.add_mul,Nat.one_mul] using Nat.le_add_right (i.val*832) 832
  have hend : (Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 832#usize).val ≤ openings.val.length := by
    rw [hn]
    exact hlen
  simpa only [hm,hn,Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel_left] using
    Parser.range_index openings (Usize.wrapping_mul i 832#usize)
      (Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 832#usize)
      hle hend

#print axioms first_right_query_cast
#print axioms first_right_slot
#print axioms first_right_query_range
end AspisRefine
