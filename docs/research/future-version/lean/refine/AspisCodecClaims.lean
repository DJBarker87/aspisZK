import AspisCodecRoundtrip
import AspisCodecWideBytes
import AspisR33Claims

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

def codecClaimsBytes (x y : aspis_core.field.wide_exact.WideExact) : Array U8 64#usize :=
  Array.from ((codecEncoderBytes x).val ++ (codecEncoderBytes y).val) (by simp)

theorem codec_array32_take (a : Array U8 32#usize) : a.val.take 32 = a.val := by
  apply List.take_of_length_le
  have := a.property
  scalar_tac

/-- The actual row-33 copy operations concatenate the two native encodings. -/
theorem claims_bytes_returns (x y : aspis_core.field.wide_exact.WideExact) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes x y =
      Result.ok (codecClaimsBytes x y) := by
  simp [aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes,
    wide_encoder_returns,core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice,Array.to_slice,Array.from_slice,
    Array.repeat,Aeneas.Std.lift,Slice.len,Slice.length,List.slice,
    List.setSlice!,List.take_append,List.drop_append,codec_array32_take,codecClaimsBytes]

/-- Concrete writer bytes in the existing field model. -/
theorem codecEncoderBytes_model (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    codecModelBytes (Array.to_slice (codecEncoderBytes x)) = AspisR1.FoldedLeafCodec.encodeWide (absE x) := by
  obtain ⟨bytes,hr,he⟩ := wide_to_le_bytes_refines x hx
  rw [wide_encoder_returns] at hr
  have hh : codecEncoderBytes x = bytes := by simpa only [Result.ok.injEq] using hr
  rw [← hh] at he
  exact he

/-- Row 33 obligation 1: literal emitted claims_bytes equals the retained payload. -/
theorem claims_bytes_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    ∃ bytes : Array U8 64#usize,
      aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes x y = Result.ok bytes ∧
      codecModelBytes (Array.to_slice bytes) = AspisR33.claimsPayload (absE x) (absE y) := by
  refine ⟨codecClaimsBytes x y,claims_bytes_returns x y, ?_⟩
  have h0 := codecEncoderBytes_model x hx
  have h1 := codecEncoderBytes_model y hy
  rw [codecModelBytes_as_map] at h0 h1 ⊢
  simp only [Array.to_slice,Slice.from_val,codecClaimsBytes,Array.from_val,List.map_append]
  simp only [Array.to_slice,Slice.from_val] at h0 h1
  rw [h0,h1]
  simp [AspisR33.claimsPayload,AspisR1.SelectedFieldSequenceCodec.encodeWide,
    AspisR1.FixedWidthDecoder.encode,List.ofFn_succ]

#print axioms codec_array32_take
#print axioms claims_bytes_returns
#print axioms codecEncoderBytes_model
#print axioms claims_bytes_refines
end AspisRefine
