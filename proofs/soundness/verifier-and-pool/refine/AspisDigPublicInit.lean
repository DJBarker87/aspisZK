import AspisDigSemantic

/-! Opaque public-byte initialization, including its entire slice-domain
length rejection. This neither parses nor constructs the public bytes. -/
set_option autoImplicit false
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

/-- The emitted public-length check is exact; it is not a wrapping cast. -/
theorem public_init_behavior (H : Oracle) (pub : Slice U8) (root : State) :
    aspis_r1_cost_probe.r1_wire.SemanticTranscript.new (dig H) () pub (bytesOf root) =
      if pub.val.length ≤ U32.max then
        .ok (.Ok (⟨bytesOf (H (AspisR1.RawTranscriptFrameBytes.publicInit
          (pub.val.map byteOf) root)), (), 0#u8⟩ : T))
      else .ok (.Err .Public) := by
  have hp : (Slice.len pub).val = pub.val.length := by simp
  by_cases h : pub.val.length ≤ U32.max
  · have hb : pub.val.length ≤ 4294967295 := by
      simpa [U32.max, U32.numBits] using h
    have hc : (UScalar.cast .U32 (Slice.len pub)).val = pub.val.length := by
      rw [UScalar.cast_val_eq, hp, UScalarTy.U32_numBits_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have ht : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len pub) =
        .ok (.Ok (UScalar.cast .U32 (Slice.len pub))) := by
      simp [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
        core.num.tryFromUScalar, UScalar.max, hp, h, hb]
    simp only [aspis_r1_cost_probe.r1_wire.SemanticTranscript.new, ht,
      h, ite_true, bind_tc_eq, bind_ok, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, lift]
    simp [dig, flatten, Aeneas.Std.Array.to_slice, Transcript.u32_bytes, hc,
      aspis_r1_cost_probe.r1_wire.DOMAIN, AspisR1.RawTranscriptFrameBytes.publicInit,
      AspisR1.RawTranscriptFrameBytes.semanticDomain, AspisR1.RawTranscriptFrameBytes.lengthBytes,
      ← Transcript.bytesOf_bytes, Transcript.arrayBytes, byteOf, List.append_assoc]
  · simp [aspis_r1_cost_probe.r1_wire.SemanticTranscript.new,
      core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
      core.num.tryFromUScalar, UScalar.max, hp, h,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once]

#print axioms public_init_behavior
end AspisRefine.SemanticTranscript
