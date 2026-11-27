import AspisCodecEncode
import AspisRows40Protocol

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisR1.RetainedFieldByteCodec

theorem codec_array4_model_bytes (a : Array U8 4#usize) :
    a.val.map codecByte = List.ofFn (codecWordBytes a) := by
  have hl : a.val.length = 4 := by have := a.property; scalar_tac
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_ofFn,codecWordBytes]

/-- The row-protocol natural-word format equals the native u32 writer. -/
theorem codec_u32_wideBytes (w : U32) :
    (core.num.U32.to_le_bytes w).val.map codecByte = AspisRows40.Protocol.u32le w.val := by
  rw [codec_array4_model_bytes,codec_u32_to_le_bytes]
  unfold AspisRows40.Protocol.u32le AspisR1.PublicInitFrame.lengthBytes
  congr 1
  funext i
  fin_cases i <;> apply Fin.ext
  · change w.val % 256 = (w.val / 1) % 256
    simp
  · rfl
  · rfl
  · rfl

def codecWideLimbs (x : aspis_core.field.wide_exact.WideExact) : List Nat :=
  [x.c0.c0.a.val,x.c0.c0.b.val,x.c0.c1.a.val,x.c0.c1.b.val,
    x.c1.c0.a.val,x.c1.c0.b.val,x.c1.c1.a.val,x.c1.c1.b.val]

theorem codecModelBytes_as_map (bytes : Slice U8) :
    codecModelBytes bytes = bytes.val.map codecByte := rfl

/-- Exact equality to wideBytes, for arbitrary source representatives. -/
theorem wide_to_le_bytes_wideBytes (x : aspis_core.field.wide_exact.WideExact) :
    codecModelBytes (Array.to_slice (codecEncoderBytes x)) =
      AspisRows40.Protocol.wideBytes (codecWideLimbs x) := by
  rw [codecModelBytes_as_map]
  simp only [Array.to_slice,Slice.from_val]
  rw [codecEncoderBytes_val]
  simp only [List.map_append,codec_u32_wideBytes,
    AspisRows40.Protocol.wideBytes,codecWideLimbs,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

#print axioms codecModelBytes_as_map
#print axioms codec_array4_model_bytes
#print axioms codec_u32_wideBytes
#print axioms wide_to_le_bytes_wideBytes
end AspisRefine
