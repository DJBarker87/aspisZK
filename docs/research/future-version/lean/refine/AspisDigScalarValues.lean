import AspisDigSamplerValues
import AspisDigSamplingSource

set_option autoImplicit false
namespace AspisRefine.Transcript
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

/-- Pointwise value and continuation-state equality for scalar_k under dig H.
The byte-frame domain is the source's ordinary row range. -/
theorem scalar_k_model (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    (do let (q,t) ← aspis_r1_cost_probe.transcript.Transcript.scalar_k
          (dig H) ⟨bytesOf s, ()⟩ row payload
        Result.ok (absQM31 q,t)) =
      .ok (R0P.SemSource.qm31Sample (step H a).1, (⟨bytesOf (step H a).2,()⟩ : T)) := by
  dsimp only
  rw [(scalar_k_byte_behavior H s row bounded payload).1]
  simp only [scalarKFinish, SamplerValues.qm31_sample_total, bind_ok,
    SamplerDecode.from_qm31_total, lift, aspis_r1_cost_probe.trace.value,
    SamplerValues.qm31_sample_model]
  simp only [bind_tc_eq, bind_ok, SamplerValues.qm31_sample_model]

/-- Pointwise equality for the ordinary branch of scalar, including the emitted
continuation state. The nonzero branch consumes the separate gamma theorem. -/
theorem scalar_ordinary_model (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    (do let (q,t) ← aspis_r1_cost_probe.transcript.Transcript.scalar
          (dig H) ⟨bytesOf s, ()⟩ row payload false
        Result.ok (absE q,t)) =
      .ok (R0C.ModuloField.ordinary (step H a).1, (⟨bytesOf (step H a).2,()⟩ : T)) := by
  dsimp only
  rw [(scalar_byte_behavior H s row bounded payload false).1]
  let b := (step H (H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
    (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)))).1
  have ht : aspis_r1_cost_probe.sampler.ordinary_sample (bytesOf b) =
      .ok ⟨SamplerDecode.canonQ (SamplerDecode.lowQ (SamplerValues.digits8 (bytesOf b))),
        SamplerDecode.canonQ (SamplerDecode.highQ (SamplerValues.digits8 (bytesOf b)))⟩ := by
    simp only [aspis_r1_cost_probe.sampler.ordinary_sample,
      SamplerValues.low_digits_total, bind_ok, SamplerDecode.decode8_total]
    rfl
  have hv := SamplerValues.ordinary_sample_model b
  rw [ht] at hv
  simp only [bind_tc_eq, bind_ok, Result.ok.injEq] at hv
  dsimp only [b] at ht hv
  simp only [scalarFinish, Bool.false_eq_true, ite_false, ht, bind_ok,
    lift, aspis_r1_cost_probe.trace.value]
  simp only [bind_tc_eq, bind_ok, hv]

#print axioms scalar_k_model
#print axioms scalar_ordinary_model
end AspisRefine.Transcript
