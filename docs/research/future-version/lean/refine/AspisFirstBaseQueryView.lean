import AspisParserSlices
import AspisParserLayout
import AspisGeometryNoWrap

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- The actual fixed-size prefix of one opening; the only hypothesis is
that this prefix exists. No decoding or scan fact is stored in this view. -/
def firstQuery480 (openings : Slice U8) (i : Fin 22)
    (hlen : i.val*832+480 ≤ openings.val.length) : Array U8 480#usize :=
  Array.from (Parser.byteSlice openings (i.val*832) 480).val (by
    rw [Parser.byteSlice_length _ _ _ hlen]
    simp only [UScalar.ofNatCore_val_eq])

/-- The actual checked source range, including both no-wrap sites. -/
theorem first_query480_range (openings : Slice U8) (i : Usize) (hi : i.val < 22)
    (hlen : i.val*832+480 ≤ openings.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
      ⟨Usize.wrapping_mul i 832#usize,
        Usize.wrapping_add (Usize.wrapping_mul i 832#usize) 480#usize⟩ =
      Result.ok (Parser.byteSlice openings (i.val*832) 480) := by
  have hm : (Usize.wrapping_mul i 832#usize).val = i.val*832 := by
    apply geometry_small_mul
    change i.val*832 < 4294967296
    omega
  have ha : (Usize.wrapping_add (Usize.wrapping_mul i 832#usize) 480#usize).val = i.val*832+480 := by
    rw [geometry_small_add,hm,UScalar.ofNatCore_val_eq]
    rw [hm]
    change i.val*832+480 < 4294967296
    omega
  have hle : (Usize.wrapping_mul i 832#usize).val ≤
      (Usize.wrapping_add (Usize.wrapping_mul i 832#usize) 480#usize).val := by
    simp only [hm,ha]
    exact Nat.le_add_right _ _
  have hend : (Usize.wrapping_add (Usize.wrapping_mul i 832#usize) 480#usize).val ≤ openings.val.length := by
    simpa only [ha] using hlen
  simpa only [hm,ha,Nat.add_sub_cancel_left] using Parser.range_index openings
    (Usize.wrapping_mul i 832#usize) (Usize.wrapping_add (Usize.wrapping_mul i 832#usize) 480#usize) hle hend

theorem first_query480_array (openings : Slice U8) (i : Fin 22)
    (hlen : i.val*832+480 ≤ openings.val.length) :
    core.array.TryFromSharedArraySlice.try_from 480#usize
      (Parser.byteSlice openings (i.val*832) 480) = Result.ok (.Ok (firstQuery480 openings i hlen)) := by
  have ls : (Parser.byteSlice openings (i.val*832) 480).val.length = 480 :=
    Parser.byteSlice_length _ _ _ hlen
  have hl : Slice.len (Parser.byteSlice openings (i.val*832) 480) = 480#usize := by
    apply UScalar.val_eq_imp
    simp only [Slice.len_val,ls,UScalar.ofNatCore_val_eq]
  simp only [core.array.TryFromSharedArraySlice.try_from,hl,_root_.dite_true,firstQuery480]

/-- Full executed prefix of base_accumulate's query body. -/
theorem first_query480_view (openings : Slice U8) (i : Usize) (hi : i.val < 22)
    (hlen : i.val*832+480 ≤ openings.val.length) :
    (do let opening ← aspis_r1_cost_probe.compact.OPENING
        let lo ← lift (Usize.wrapping_mul i opening)
        let hi ← lift (Usize.wrapping_add (Usize.wrapping_mul i opening) 480#usize)
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          openings ⟨lo,hi⟩
        core.array.TryFromSharedArraySlice.try_from 480#usize s) =
      Result.ok (.Ok (firstQuery480 openings ⟨i.val,hi⟩ hlen)) := by
  simp only [Parser.opening_bytes,bind_ok,bind_lift,first_query480_range openings i hi hlen,
    first_query480_array openings ⟨i.val,hi⟩ hlen]

#print axioms first_query480_range
#print axioms first_query480_array
#print axioms first_query480_view
end AspisRefine
