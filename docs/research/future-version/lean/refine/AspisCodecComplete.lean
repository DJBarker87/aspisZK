import AspisCodecDecodePair

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisR1.RetainedFieldByteCodec
open AspisV8R15.ExactTowerBase

/-- The fixed-array M31 interface also agrees with the list model on those same bytes. -/
theorem m31_from_le_bytes_list_refines (a : Array U8 4#usize) :
    (do let v ← aspis_core.field.M31.from_le_bytes a
        Result.ok (v.map absM31)) =
      Result.ok ((decodeM31Bytes (codecModelBytes (Array.to_slice a))).map
        (fun x => (x.val : M31Exact))) := by
  rw [codecModelBytes_as_map]
  simp only [Array.to_slice,Slice.from_val,codec_array4_model_bytes,decodeM31Bytes,
    AspisR1.ListFieldCodec.fixedBytes?_ofFn,Option.bind_some]
  exact m31_from_le_bytes_refines a

/-- Canonical CM31 success iff both retained canonical word decoders accept. -/
theorem cm31_from_le_bytes_accepts_iff (bytes : Slice U8) (h : bytes.val.length = 8) :
    (∃ x, aspis_core.field.CM31.from_le_bytes bytes = Result.ok (some x) ∧ CanonCM31 x) ↔
      ∃ a b, decodeM31Bytes ((codecModelBytes bytes).take 4) = some a ∧
        decodeM31Bytes (((codecModelBytes bytes).drop 4).take 4) = some b := by
  obtain ⟨result,hr,he,hc⟩ := cm31_from_le_bytes_exact bytes h
  have hp := congrArg Option.isSome he
  simp only [Option.isSome_map] at hp
  rw [hr]
  cases result <;>
    cases h0 : decodeM31Bytes ((codecModelBytes bytes).take 4) <;>
    cases h1 : decodeM31Bytes (((codecModelBytes bytes).drop 4).take 4) <;> simp_all

/-- Actual emitted writer equality with the row-protocol natural-limb format. -/
theorem wide_to_le_bytes_protocol_refines (x : aspis_core.field.wide_exact.WideExact) :
    ∃ bytes : Array U8 32#usize,
      aspis_core.field.wide_exact.WideExact.to_le_bytes x = Result.ok bytes ∧
      codecModelBytes (Array.to_slice bytes) = AspisRows40.Protocol.wideBytes (codecWideLimbs x) :=
  ⟨codecEncoderBytes x,wide_encoder_returns x,wide_to_le_bytes_wideBytes x⟩

/-- The other claimsPayload interface, using the pinned natural-limb order. -/
theorem claims_bytes_protocol_refines (x y : aspis_core.field.wide_exact.WideExact) :
    ∃ bytes : Array U8 64#usize,
      aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes x y = Result.ok bytes ∧
      codecModelBytes (Array.to_slice bytes) =
        AspisRows40.Protocol.claimsPayload (codecWideLimbs x) (codecWideLimbs y) := by
  refine ⟨codecClaimsBytes x y,claims_bytes_returns x y, ?_⟩
  have h0 := wide_to_le_bytes_wideBytes x
  have h1 := wide_to_le_bytes_wideBytes y
  rw [codecModelBytes_as_map] at h0 h1 ⊢
  simp only [Array.to_slice,Slice.from_val,codecClaimsBytes,Array.from_val,List.map_append]
  simp only [Array.to_slice,Slice.from_val] at h0 h1
  rw [h0,h1]
  rfl

#print axioms m31_from_le_bytes_list_refines
#print axioms cm31_from_le_bytes_accepts_iff
#print axioms wide_to_le_bytes_protocol_refines
#print axioms claims_bytes_protocol_refines
end AspisRefine
