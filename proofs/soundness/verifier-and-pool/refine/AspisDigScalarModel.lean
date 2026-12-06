import AspisDigGamma
import AspisDigScalarValues

set_option autoImplicit false
namespace AspisRefine.Transcript
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

/-- The nonzero sampler branch, with equality of its continuation state. -/
theorem scalar_gamma_model (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    (do let (q,t) ← aspis_r1_cost_probe.transcript.Transcript.scalar
          (dig H) ⟨bytesOf s, ()⟩ row payload true
        Result.ok (absE q,t)) =
      .ok (R0C.ModuloField.gamma (step H a).1, (⟨bytesOf (step H a).2,()⟩ : T)) := by
  dsimp only
  rw [(scalar_byte_behavior H s row bounded payload true).1]
  let b := (step H (H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
    (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)))).1
  have ht := SamplerGamma.gamma_total (bytesOf b)
  have hv := SamplerGamma.gamma_sample_model b
  rw [ht] at hv
  simp only [bind_tc_eq, bind_ok, Result.ok.injEq] at hv
  dsimp only [b] at ht hv
  simp only [scalarFinish, ite_true, ht, bind_ok,
    lift, aspis_r1_cost_probe.trace.value]
  simp only [bind_tc_eq, bind_ok, hv]


/-- Both scalar modes, pointwise under the ideal digest instance. -/
theorem scalar_model (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) (nonzero : Bool) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    (do let (q,t) ← aspis_r1_cost_probe.transcript.Transcript.scalar
          (dig H) ⟨bytesOf s, ()⟩ row payload nonzero
        Result.ok (absE q,t)) =
      .ok ((if nonzero then R0C.ModuloField.gamma (step H a).1
        else R0C.ModuloField.ordinary (step H a).1), (⟨bytesOf (step H a).2,()⟩ : T)) := by
  cases nonzero
  · exact scalar_ordinary_model H s row bounded payload
  · exact scalar_gamma_model H s row bounded payload

#print axioms scalar_gamma_model
#print axioms scalar_model
end AspisRefine.Transcript
