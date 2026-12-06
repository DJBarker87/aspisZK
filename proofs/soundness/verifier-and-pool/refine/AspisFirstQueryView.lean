import AspisParserSlices
import AspisParserLayout
import AspisGeometryNoWrap

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- The actual fixed-size prefix of one opening; the only hypothesis is
that this prefix exists. No decoding or scan fact is stored in this view. -/
def firstQuery608 (openings : Slice U8) (i : Fin 22)
    (hlen : i.val*832+608 ≤ openings.val.length) : Array U8 608#usize :=
  Array.from (Parser.byteSlice openings (i.val*832) 608).val (by
    rw [Parser.byteSlice_length _ _ _ hlen]
    simp only [UScalar.ofNatCore_val_eq])

/-- The actual checked source range, including both no-wrap sites. -/
theorem first_query608_range (openings : Slice U8) (i : Usize) (hi : i.val < 22)
    (hlen : i.val*832+608 ≤ openings.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
      ⟨Usize.wrapping_mul i 832#usize,
        Usize.wrapping_add (Usize.wrapping_mul i 832#usize) 608#usize⟩ =
      Result.ok (Parser.byteSlice openings (i.val*832) 608) := by
  have hm : (Usize.wrapping_mul i 832#usize).val = i.val*832 := by
    apply geometry_small_mul
    change i.val*832 < 4294967296
    omega
  have ha : (Usize.wrapping_add (Usize.wrapping_mul i 832#usize) 608#usize).val = i.val*832+608 := by
    rw [geometry_small_add,hm,UScalar.ofNatCore_val_eq]
    rw [hm]
    change i.val*832+608 < 4294967296
    omega
  have hle : (Usize.wrapping_mul i 832#usize).val ≤
      (Usize.wrapping_add (Usize.wrapping_mul i 832#usize) 608#usize).val := by
    simp only [hm,ha]
    exact Nat.le_add_right _ _
  have hend : (Usize.wrapping_add (Usize.wrapping_mul i 832#usize) 608#usize).val ≤ openings.val.length := by
    simpa only [ha] using hlen
  simpa only [hm,ha,Nat.add_sub_cancel_left] using Parser.range_index openings
    (Usize.wrapping_mul i 832#usize) (Usize.wrapping_add (Usize.wrapping_mul i 832#usize) 608#usize) hle hend

theorem first_query608_array (openings : Slice U8) (i : Fin 22)
    (hlen : i.val*832+608 ≤ openings.val.length) :
    core.array.TryFromSharedArraySlice.try_from 608#usize
      (Parser.byteSlice openings (i.val*832) 608) = Result.ok (.Ok (firstQuery608 openings i hlen)) := by
  have ls : (Parser.byteSlice openings (i.val*832) 608).val.length = 608 :=
    Parser.byteSlice_length _ _ _ hlen
  have hl : Slice.len (Parser.byteSlice openings (i.val*832) 608) = 608#usize := by
    apply UScalar.val_eq_imp
    simp only [Slice.len_val,ls,UScalar.ofNatCore_val_eq]
  simp only [core.array.TryFromSharedArraySlice.try_from,hl,_root_.dite_true,firstQuery608]

/-- Full executed prefix of extension_lane's query body. -/
theorem first_query608_view (openings : Slice U8) (i : Usize) (hi : i.val < 22)
    (hlen : i.val*832+608 ≤ openings.val.length) :
    (do let opening ← aspis_r1_cost_probe.compact.OPENING
        let lo ← lift (Usize.wrapping_mul i opening)
        let hi ← lift (Usize.wrapping_add (Usize.wrapping_mul i opening) 608#usize)
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          openings ⟨lo,hi⟩
        core.array.TryFromSharedArraySlice.try_from 608#usize s) =
      Result.ok (.Ok (firstQuery608 openings ⟨i.val,hi⟩ hlen)) := by
  simp only [Parser.opening_bytes,bind_ok,bind_lift,first_query608_range openings i hi hlen,
    first_query608_array openings ⟨i.val,hi⟩ hlen]

#print axioms first_query608_range
#print axioms first_query608_array
#print axioms first_query608_view
end AspisRefine
