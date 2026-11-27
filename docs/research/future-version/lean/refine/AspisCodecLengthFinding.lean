import AspisAbsField
import R1ListFieldCodec

/-! Counterexample to unrestricted exact-length QM31 decoder correspondence.
The witness has only 17 bytes; no field enumeration or large recurrence is reduced. -/
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisR1.RetainedFieldByteCodec

def codecZero17 : Slice U8 :=
  Slice.from (List.replicate 17 0#u8) (by scalar_tac)

/-- Preserve the value of every emitted byte in the retained model carrier. -/
def codecModelBytes (bytes : Slice U8) : List AspisR1.RetainedFieldByteCodec.Byte :=
  bytes.val.map (fun b => ⟨b.val, by
    have hb := U8.le_max b
    change b.val ≤ 255 at hb
    omega⟩)

private theorem read_zero_word
    (h : ([0#u8, 0#u8, 0#u8, 0#u8] : List U8).length = (4#usize).val) :
    core.num.U32.from_le_bytes (Array.from [0#u8, 0#u8, 0#u8, 0#u8] h) = 0#u32 := by
  apply UScalar.val_eq_imp
  change ((BitVec.fromLEBytes
    ((Array.from [0#u8, 0#u8, 0#u8, 0#u8] h).val.map U8.bv)).cast (by simp)).toNat = 0
  simp only [BitVec.toNat_cast]
  rfl

theorem qm31_accepts_trailing_zero :
    aspis_core.field.QM31.from_le_bytes codecZero17 =
      Result.ok (some aspis_core.field.QM31.ZERO) := by
  simp [codecZero17, aspis_core.field.QM31.from_le_bytes,
    aspis_core.field.CM31.from_le_bytes, aspis_core.field.M31.from_le_bytes,
    core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.array.TryFromArrayCopySlice.try_from,
    aspis_core.field.P, aspis_core.field.QM31.ZERO,
    read_zero_word, Aeneas.Std.lift]

theorem model_qm31_rejects_trailing_zero :
    decodeQM31Bytes (List.replicate 17 (0 : AspisR1.RetainedFieldByteCodec.Byte)) = none := by
  simp [decodeQM31Bytes, fixedBytes?]

/-- A concrete canonical accepted source value has no strict model decoding
of the same 17 literal zero bytes. No exact-width precondition is inserted. -/
theorem unrestricted_qm31_codec_counterexample :
    (aspis_core.field.QM31.from_le_bytes codecZero17 =
      Result.ok (some aspis_core.field.QM31.ZERO) ∧
      CanonQM31 aspis_core.field.QM31.ZERO) ∧
    decodeQM31Bytes (List.replicate 17 (0 : AspisR1.RetainedFieldByteCodec.Byte)) = none :=
  ⟨⟨qm31_accepts_trailing_zero, qm31_zero_canon⟩,
    model_qm31_rejects_trailing_zero⟩

/-- Even the success-existence part of the unrestricted equivalence is false. -/
theorem qm31_unrestricted_success_equivalence_false :
    ¬ (∀ bytes : Slice U8,
      (∃ v, aspis_core.field.QM31.from_le_bytes bytes = Result.ok (some v) ∧
        CanonQM31 v) ↔
      (∃ limbs, decodeQM31Bytes (codecModelBytes bytes) = some limbs)) := by
  intro h
  have hm := (h codecZero17).mp
    ⟨aspis_core.field.QM31.ZERO, qm31_accepts_trailing_zero, qm31_zero_canon⟩
  simpa [codecModelBytes, codecZero17, decodeQM31Bytes, fixedBytes?] using hm

#print axioms qm31_unrestricted_success_equivalence_false
#print axioms qm31_accepts_trailing_zero
#print axioms model_qm31_rejects_trailing_zero
#print axioms unrestricted_qm31_codec_counterexample
end AspisRefine
