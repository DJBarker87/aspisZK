import AspisFinalRange
import AspisParserScalar

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

theorem final_opening_size : aspis_r1_cost_probe.compact.OPENING = Result.ok 832#usize := by
  simp only [aspis_r1_cost_probe.compact.OPENING]
  rw [Parser.usize_add_result 480#usize 128#usize 608#usize (by decide)]
  simp only [bind_ok]
  rw [Parser.usize_add_result 608#usize 32#usize 640#usize (by decide)]
  simp only [bind_ok]
  rw [Parser.usize_add_result 640#usize 32#usize 672#usize (by decide)]
  simp only [bind_ok]
  rw [Parser.usize_add_result 672#usize 128#usize 800#usize (by decide)]
  simp only [bind_ok]
  exact Parser.usize_add_result 800#usize 32#usize 832#usize (by decide)

/-- Every wrapping address in the opening-read prefix is width generically
exact, on the loop's 22-query domain. -/
theorem final_second_record_indices (i : Usize) (hi : i.val < 22) :
    (Usize.wrapping_mul i 832#usize).val = i.val*832 ∧
    (Usize.wrapping_add i 1#usize).val = i.val+1 ∧
    (Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 832#usize).val = (i.val+1)*832 := by
  have h0 : (Usize.wrapping_mul i 832#usize).val = i.val*832 := by
    apply geometry_small_mul; change i.val*832 < 4294967296; omega
  have h1 : (Usize.wrapping_add i 1#usize).val = i.val+1 := by
    apply geometry_small_add; change i.val+1 < 4294967296; omega
  have h2 : (Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 832#usize).val = (i.val+1)*832 := by
    have hb : (Usize.wrapping_add i 1#usize).val*(832#usize).val < 4294967296 := by
      rw [h1]; change (i.val+1)*832 < 4294967296; omega
    simpa only [h1,UScalar.ofNatCore_val_eq] using geometry_small_mul _ _ hb
  exact ⟨h0,h1,h2⟩

def finalSecondRecord (bytes : Slice U8) (j : Nat) : Slice U8 :=
  Slice.from (bytes.val.slice (j*832) ((j+1)*832)) (by
    have := List.slice_length_le (j*832) ((j+1)*832) bytes.val
    have := bytes.property
    omega)

/-- Whole-domain result for the exact opening slice expression in the emitted
body. A missing opening panics; surplus bytes are ignored. -/
theorem final_second_record_slice (bytes : Slice U8) (i : Usize) (hi : i.val < 22) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
      {start := Usize.wrapping_mul i 832#usize,
       «end» := Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 832#usize} =
      if (i.val+1)*832 ≤ bytes.val.length then Result.ok (finalSecondRecord bytes i.val)
      else Result.fail .panic := by
  obtain ⟨h0,h1,h2⟩ := final_second_record_indices i hi
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    h0,h2,finalSecondRecord,show i.val*832 ≤ (i.val+1)*832 by omega]

#print axioms final_opening_size
#print axioms final_second_record_indices
#print axioms final_second_record_slice
end AspisRefine
