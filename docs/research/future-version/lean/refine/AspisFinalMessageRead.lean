import AspisFinalRange
import AspisCodecWide

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

def finalMessageCell (bytes : Slice U8) (j : Nat) : Slice U8 :=
  Slice.from (bytes.val.slice (32*j) (32*j+32)) (by
    have := List.slice_length_le (32*j) (32*j+32) bytes.val
    have := bytes.property
    omega)

/-- Actual final-message field read on every byte value in its read domain.
A noncanonical cell aborts in unwrap; it is not a clean Error.Parse branch. -/
theorem final_message_field_read (bytes : Slice U8) (j : Usize)
    (hj : j.val < 64) (hl : 32*j.val+32 ≤ bytes.val.length) :
    ∃ o : Option aspis_core.field.wide_exact.WideExact,
      aspis_r1_cost_probe.weights.field bytes j = core.option.Option.unwrap o ∧
      o.map absE = AspisR1.FoldedLeafCodec.decodeWide
        (codecModelBytes (finalMessageCell bytes j.val)) ∧
      (∀ z, o = some z → CanonE z) := by
  obtain ⟨o,ho,eo,co⟩ := wide_from_le_bytes_refines (finalMessageCell bytes j.val)
  have hm : (Usize.wrapping_mul j 32#usize).val = j.val*32 := by
    apply geometry_small_mul; change j.val*32 < 4294967296; omega
  have ha : (Usize.wrapping_add j 1#usize).val = j.val+1 := by
    apply geometry_small_add; change j.val+1 < 4294967296; omega
  have hm' : (Usize.wrapping_mul (Usize.wrapping_add j 1#usize) 32#usize).val = (j.val+1)*32 := by
    have hb : (Usize.wrapping_add j 1#usize).val*(32#usize).val < 4294967296 := by
      rw [ha]; change (j.val+1)*32 < 4294967296; omega
    simpa only [ha,UScalar.ofNatCore_val_eq] using geometry_small_mul _ _ hb
  have hs : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
      {start := Usize.wrapping_mul j 32#usize,
       «end» := Usize.wrapping_mul (Usize.wrapping_add j 1#usize) 32#usize} =
      Result.ok (finalMessageCell bytes j.val) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      hm,hm',finalMessageCell,Nat.mul_comm,Nat.add_mul,Nat.mul_add,hl]
  simp only [core.slice.index.Slice.index] at hs
  exact ⟨o,by simp only [aspis_r1_cost_probe.weights.field,core.slice.index.Slice.index,bind_lift,hs,ho,bind_ok],eo,co⟩

/-- Canonical model decode supplies both successful execution and canonical
output of the actual read. The byte-level premise is exactly the named
canonical-final-message precondition, specialized to this cell. -/
theorem final_message_field_canonical (bytes : Slice U8) (j : Usize)
    (hj : j.val < 64) (hl : 32*j.val+32 ≤ bytes.val.length)
    (v : AspisWideTower.WideExact)
    (hv : AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell bytes j.val)) = some v) :
    ∃ z, aspis_r1_cost_probe.weights.field bytes j = Result.ok z ∧
      CanonE z ∧ absE z = v := by
  obtain ⟨o,ho,eo,co⟩ := final_message_field_read bytes j hj hl
  rw [hv] at eo
  cases o with
  | none => simp at eo
  | some z =>
    refine ⟨z,?_,co z rfl,?_⟩
    · simpa [core.option.Option.unwrap] using ho
    · simpa using eo

/-- A short cell's slice indexing panics before the strict decoder is called. -/
theorem final_message_field_short (bytes : Slice U8) (j : Usize)
    (hj : j.val < 64) (hl : bytes.val.length < 32*j.val+32) :
    aspis_r1_cost_probe.weights.field bytes j = Result.fail .panic := by
  have hm : (Usize.wrapping_mul j 32#usize).val = j.val*32 := by
    apply geometry_small_mul; change j.val*32 < 4294967296; omega
  have ha : (Usize.wrapping_add j 1#usize).val = j.val+1 := by
    apply geometry_small_add; change j.val+1 < 4294967296; omega
  have hm' : (Usize.wrapping_mul (Usize.wrapping_add j 1#usize) 32#usize).val = (j.val+1)*32 := by
    have hb : (Usize.wrapping_add j 1#usize).val*(32#usize).val < 4294967296 := by
      rw [ha]; change (j.val+1)*32 < 4294967296; omega
    simpa only [ha,UScalar.ofNatCore_val_eq] using geometry_small_mul _ _ hb
  have hs : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
      {start := Usize.wrapping_mul j 32#usize,
       «end» := Usize.wrapping_mul (Usize.wrapping_add j 1#usize) 32#usize} = Result.fail .panic := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      hm,hm',Nat.mul_comm,Nat.add_mul,Nat.mul_add,show ¬32*j.val+32 ≤ bytes.val.length by omega]
  simp only [core.slice.index.Slice.index] at hs
  simp [aspis_r1_cost_probe.weights.field,bind_lift,hs]

/-- A successful model cell decode forces the actual 32-byte read bound. -/
theorem final_message_decode_bound (bytes : Slice U8) (j : Nat)
    (v : AspisWideTower.WideExact)
    (hv : AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (finalMessageCell bytes j)) = some v) :
    32*j+32 ≤ bytes.val.length := by
  by_contra hbad
  have hlen : (finalMessageCell bytes j).val.length ≠ 32 := by
    simp [finalMessageCell,List.slice_length]; omega
  obtain ⟨o,ho,eo,co⟩ := wide_from_le_bytes_refines (finalMessageCell bytes j)
  rw [wide_from_le_bytes_wrong_length _ hlen] at ho
  have hn : o = none := by simpa using ho.symm
  simp only [hn,Option.map_none,hv] at eo
  contradiction

/-- Exact abort for a noncanonical or missing cell, on the whole byte domain. -/
theorem final_message_field_invalid (bytes : Slice U8) (j : Usize) (hj : j.val < 64)
    (hv : AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (finalMessageCell bytes j.val)) = none) :
    aspis_r1_cost_probe.weights.field bytes j = Result.fail .panic := by
  by_cases hl : 32*j.val+32 ≤ bytes.val.length
  · obtain ⟨o,ho,eo,co⟩ := final_message_field_read bytes j hj hl
    rw [hv] at eo
    cases o with
    | none => simpa [core.option.Option.unwrap] using ho
    | some x => simp at eo
  · exact final_message_field_short bytes j hj (by omega)

#print axioms final_message_field_read
#print axioms final_message_field_canonical
#print axioms final_message_field_short
#print axioms final_message_decode_bound
#print axioms final_message_field_invalid
end AspisRefine
