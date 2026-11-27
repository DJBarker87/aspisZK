import AspisFirstQueryView

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- The complementary checked-slice branch aborts, before array conversion. -/
theorem first_query608_short (openings : Slice U8) (i : Usize) (hi : i.val < 22)
    (hlen : openings.val.length < i.val*832+608) :
    (do let opening ← aspis_r1_cost_probe.compact.OPENING
        let lo ← lift (Usize.wrapping_mul i opening)
        let hi ← lift (Usize.wrapping_add (Usize.wrapping_mul i opening) 608#usize)
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          openings ⟨lo,hi⟩
        core.array.TryFromSharedArraySlice.try_from 608#usize s) = Result.fail .panic := by
  have hm : (Usize.wrapping_mul i 832#usize).val = i.val*832 := by
    apply geometry_small_mul
    change i.val*832 < 4294967296
    omega
  have ha : (Usize.wrapping_add (Usize.wrapping_mul i 832#usize) 608#usize).val = i.val*832+608 := by
    rw [geometry_small_add,hm,UScalar.ofNatCore_val_eq]
    rw [hm]
    change i.val*832+608 < 4294967296
    omega
  simp only [Parser.opening_bytes,bind_ok,bind_lift,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    UScalar.le_equiv,hm,ha,show ¬i.val*832+608 ≤ openings.val.length from Nat.not_le_of_lt hlen,
    and_false,ite_false,bind_fail]

/-- Every opening length, on the actual query guard: precise prefix view or
abort. No exact/full-opening-length precondition is silently substituted. -/
theorem first_query608_cases (openings : Slice U8) (i : Usize) (hi : i.val < 22) :
    (do let opening ← aspis_r1_cost_probe.compact.OPENING
        let lo ← lift (Usize.wrapping_mul i opening)
        let hi ← lift (Usize.wrapping_add (Usize.wrapping_mul i opening) 608#usize)
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          openings ⟨lo,hi⟩
        core.array.TryFromSharedArraySlice.try_from 608#usize s) =
      if h : i.val*832+608 ≤ openings.val.length then
        Result.ok (.Ok (firstQuery608 openings ⟨i.val,hi⟩ h)) else Result.fail .panic := by
  split_ifs with h
  · exact first_query608_view openings i hi h
  · exact first_query608_short openings i hi (by omega)

#print axioms first_query608_short
#print axioms first_query608_cases
end AspisRefine
