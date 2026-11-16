import AspisDigScalarValues

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Literal next absorb/squeeze state for a round's 64-byte payload. -/
def finalRoundDuplex (H : Oracle) (s : State) (row : U8) (payload : Slice U8) : State × State :=
  step H (H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
    (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)))

/-- Canonical actual challenge and exact state under the requested dig H
interface. This composes P0-DIG's byte behaviour and selected sampler. -/
theorem final_round_scalar_refines (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    ∃ q, aspis_r1_cost_probe.transcript.Transcript.scalar_k (dig H)
        ⟨bytesOf s,()⟩ row payload = Result.ok
          (q,(⟨bytesOf (finalRoundDuplex H s row payload).2,()⟩ : Transcript.T)) ∧
      CanonQM31 q ∧ absQM31 q = R0P.SemSource.qm31Sample (finalRoundDuplex H s row payload).1 := by
  refine ⟨_,?_,SamplerValues.qm31_sample_canon _,SamplerValues.qm31_sample_model _⟩
  rw [(Transcript.scalar_k_byte_behavior H s row bounded payload).1]
  simp only [Transcript.scalarKFinish,SamplerValues.qm31_sample_total,bind_ok,
    SamplerDecode.from_qm31_total,lift,aspis_r1_cost_probe.trace.value]
  rfl

#print axioms final_round_scalar_refines
end AspisRefine
