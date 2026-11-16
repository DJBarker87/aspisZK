import AspisSemanticPublicBytes
import AspisCodecWord
import R1SemanticPublicWire
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisR1

def byteAbs (b : U8) : ExactLeafFieldCodec.Byte :=
  ⟨b.val, by have := U8.le_max b; change b.val ≤ 255 at this; omega⟩

theorem m31_le_bytes_model (x : aspis_core.field.M31) (hc : CanonM31 x) :
    (core.num.U32.to_le_bytes x).val.map byteAbs =
      ExactLeafFieldCodec.encodeM31 (absM31 x) := by
  have he : RetainedExactLimbCodec.m31ResidueEquiv.symm (absM31 x) =
      (⟨x.val, hc⟩ : RetainedFieldByteCodec.M31Value) := by
    apply RetainedExactLimbCodec.m31ResidueEquiv.injective
    simp only [RingEquiv.apply_symm_apply]
    apply Fin.ext
    change x.val % 2147483647 = x.val
    exact Nat.mod_eq_of_lt hc
  rw [ExactLeafFieldCodec.encodeM31, he]
  have hw := codec_u32_to_le_bytes x
  have hl : (core.num.U32.to_le_bytes x).val.length = 4 :=
    (core.num.U32.to_le_bytes x).property
  change _ = List.ofFn (RetainedFieldByteCodec.encodeWordLE (codecRawWord x))
  rw [← hw]
  obtain ⟨b0, b1, b2, b3, hs⟩ := List.length_eq_four.mp hl
  simp [codecWordBytes, hs, List.ofFn_succ, byteAbs, codecByte]

#print axioms m31_le_bytes_model
end AspisRefine.Semantic
