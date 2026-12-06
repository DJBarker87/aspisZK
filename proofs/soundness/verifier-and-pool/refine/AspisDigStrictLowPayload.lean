import AspisDigPreparedCausalState
import AspisParserPaddedCanonical
import R1SemanticCoefficientCodec

/-! Strict low-wide decoding of canonical compact values after the pinned
zero-padding expansion. No reader success is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft

/-- The existing source byte abstractions are pointwise identical. -/
theorem codec_bytes_map (s : Slice U8) : codecModelBytes s = s.val.map byteOf := by
  unfold codecModelBytes
  apply List.map_congr_left
  intro x hx
  exact Fin.ext rfl

def sourceSlice (b : Bytes) (h : b.length ≤ Usize.max) : Slice U8 :=
  Slice.from (b.map u8Of) (by simpa only [List.length_map] using h)

theorem sourceSlice_bytes (b : Bytes) (h : b.length ≤ Usize.max) :
    codecModelBytes (sourceSlice b h) = b := by
  rw [codec_bytes_map]
  simp only [sourceSlice,Slice.from_val,List.map_map,Function.comp_def]
  have he : (fun b => byteOf (u8Of b)) = (fun b : AspisV8R19.DuplexFrames.Byte => b) := by
    funext b
    exact AspisRefine.Transcript.byte_roundtrip b
  rw [he]
  simp

/-- Actual emitted padded-value validation constructs a strict low-wide
model decoder result, including its required zero upper coordinate. -/
theorem native_padded_low_decode (c : Slice U8) (hc : c.val.length = 16)
    (hcanon : canonical (Parser.modelBytes c)) :
    ∃ x : SemanticCoefficientCodec.LowWide,
      SemanticCoefficientCodec.decodeLow (codecModelBytes (Parser.paddedValueSlice c hc)) = some x := by
  obtain ⟨x,hx,hzero⟩ := (Parser.padded_value_canonical_iff c hc).mpr hcanon
  obtain ⟨res,hr,he,_⟩ := wide_from_le_bytes_refines (Parser.paddedValueSlice c hc)
  have er : res = some x := by simpa only [hx,Result.ok.injEq] using hr.symm
  rw [er] at he
  have hd : FoldedLeafCodec.decodeWide (codecModelBytes (Parser.paddedValueSlice c hc)) = some (absE x) := he.symm
  have hz : (absE x).im = 0 := by
    change absQM31 x.c1 = 0
    rw [hzero,absQM31_zero]
  refine ⟨⟨absE x,hz⟩,?_⟩
  simp only [SemanticCoefficientCodec.decodeLow,hd,Option.bind_some,dif_pos hz]

/-- Entire strict compact-domain coverage for one expanded low-wide value. -/
theorem padded_low_decode (b : Bytes) (hl : b.length = 16) (hc : canonical b) :
    ∃ x : SemanticCoefficientCodec.LowWide,
      SemanticCoefficientCodec.decodeLow (b ++ List.replicate 16 0) = some x := by
  have hfit : b.length ≤ Usize.max := by rw [hl]; scalar_tac
  let c := sourceSlice b hfit
  have hcl : c.val.length = 16 := by simp only [c,sourceSlice,Slice.from_val,List.length_map,hl]
  have hcb : codecModelBytes c = b := sourceSlice_bytes b hfit
  obtain ⟨x,hx⟩ := native_padded_low_decode c hcl (by rw [← hcb] at hc; exact hc)
  refine ⟨x,?_⟩
  have hbytes : codecModelBytes (Parser.paddedValueSlice c hcl) = b ++ List.replicate 16 0 := by
    rw [codec_bytes_map]
    simp only [Parser.paddedValueSlice,Slice.from_val,List.map_append,List.map_replicate]
    rw [← codec_bytes_map,hcb]
    rfl
  rw [hbytes] at hx
  exact hx

#print axioms codec_bytes_map
#print axioms sourceSlice_bytes
#print axioms native_padded_low_decode
#print axioms padded_low_decode
end AspisRefine.Messages
end
