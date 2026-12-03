import AspisDigQueriesModel

set_option autoImplicit false
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 AspisRefine
open AspisV8R19 AspisV8R19.SourceDuplexStep
open AspisRefine.QueryPairs AspisRefine.Transcript

/-- Reverse the success arm of the existing exact query-sampling split. The
model's accepted list is returned in native order, with the same next state.
Clean exhaustion is excluded by the model success equation, not an axiom. -/
theorem queries_converse (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (s : State) (row : U8) (bounded : row.val < 96) (payload : Slice U8)
    (indices : List Nat)
    (model : (Q22SamplerProgram.challengeRun H
      (H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
        (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)))).2.1 = .ok indices) :
    ∃ qs st,
      aspis_r1_cost_probe.transcript.Transcript.queries (dig H) ⟨bytesOf s,()⟩ row payload =
        .ok (.Ok qs,⟨bytesOf st,()⟩) ∧ qs.val.map UScalar.val = indices ∧
      st = (Q22SamplerProgram.challengeRun H
        (H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
          (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)))).2.2 := by
  obtain ⟨r,st,he,hr,hs⟩ := queries_model contract H s row bounded payload
  rw [model] at hr
  cases r with
  | Err e => cases e <;> simp only [QueryScan.finishValue,Option.some.injEq,reduceCtorEq] at hr
  | Ok qs =>
    have hi : qs.val.map UScalar.val = indices := by
      simpa only [QueryScan.finishValue,Option.some.injEq,Except.ok.injEq] using hr
    exact ⟨qs,st,he,hi,hs⟩

#check queries_converse
#print axioms queries_converse
end AspisBlitzRustConvW4
