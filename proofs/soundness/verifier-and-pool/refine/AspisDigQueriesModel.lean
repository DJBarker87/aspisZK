import AspisDigQueryPairs
import AspisDigRuntime

set_option autoImplicit false
set_option maxRecDepth 2048
namespace AspisRefine.QueryPairs
open Aeneas Aeneas.Std AspisX1
open AspisV8R19 AspisV8R19.SourceDuplexStep
open QueryScan
abbrev QueryError := aspis_core.transcript.QuerySampleError
abbrev Indices := Array U32 22#usize

def pairFinish (r : core.result.Result Indices QueryError) (b : DigestBytes) :
    core.result.Result (Indices × DigestBytes) QueryError :=
  match r with | .Ok xs => .Ok (xs,b) | .Err e => .Err e

theorem finish_exact (s : S) (h : Invariant s) :
    ∃ r, aspis_core.r0_transcript.QueryScan.finish s = .ok r ∧
      finishValue r = some (Q22WordScan.finish (absScan s)) := by
  have hf := finish_refines s h
  cases he : aspis_core.r0_transcript.QueryScan.finish s with
  | ret r => exact ⟨r,rfl,by simpa [he] using hf⟩
  | vis e k => simp [he] at hf
  | div => simp [he] at hf

theorem pairs_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (a : State) :
    ∃ r st,
      aspis_core.r0_transcript.queries_from_pairs (blocks H a) (advances H a) =
        .ok (pairFinish r (bytesOf st)) ∧
      finishValue r = some (Q22SamplerProgram.challengeRun H a).2.1 ∧
      st = (Q22SamplerProgram.challengeRun H a).2.2 := by
  obtain ⟨out,st,he,ho,hm⟩ := loop_model contract H a 8 0#usize initial
    (by simp) initial_invariant (by rfl)
  obtain ⟨r,hr,hv⟩ := finish_exact out ho
  refine ⟨r,st,?_,?_,?_⟩
  · rw [aspis_core.r0_transcript.queries_from_pairs, default_initial]
    simp [index_advances H a 7#usize (by simp), he, hr, bind_tc_eq,
      show (7#usize).val+1=8 from rfl, pairFinish,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    cases r <;> simp [bind_tc_eq]
  · rw [hv]
    exact congrArg (fun p => some p.1) hm
  · exact congrArg Prod.snd hm

end AspisRefine.QueryPairs
namespace AspisRefine.Transcript
open Aeneas Aeneas.Std AspisX1
open AspisV8R19 AspisV8R19.SourceDuplexStep
open QueryPairs

def queryFinishValue (a : DigestBytes) (r : core.result.Result Indices QueryError)
    (st : DigestBytes) : QOut :=
  match r with
  | .Ok xs => (.Ok xs, ⟨st,()⟩)
  | .Err _ => (.Err .Transcript, ⟨a,()⟩)

theorem queriesFinish_exact (a st : DigestBytes) (bs xs : Array DigestBytes 8#usize)
    (r : core.result.Result Indices QueryError)
    (hr : aspis_core.r0_transcript.queries_from_pairs bs xs = .ok (pairFinish r st)) :
    queriesFinish ⟨a,()⟩ bs xs = .ok (queryFinishValue a r st) := by
  cases r with
  | Err e => simp [queriesFinish, hr, pairFinish, queryFinishValue, queryError,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  | Ok qs =>
    have index (i : Usize) (hi : i.val<22) : Array.index_usize qs i =
        .ok (qs.val[i.val]'(by simpa using hi)) := by
      have hl : i.val < qs.val.length := by simpa using hi
      simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl]
    have total (v : U32) :
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 v =
          .ok (⟨SamplerDecode.canonQ ⟨⟨SamplerDecode.modP v, aspis_core.field.M31.ZERO⟩,
            aspis_core.field.CM31.ZERO⟩, aspis_core.field.QM31.ZERO⟩ :
            aspis_core.field.wide_exact.WideExact) := by
      simp [aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31,
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
        aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
        aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
        aspis_core.field.CM31.from_m31, aspis_core.field.QM31.from_cm31,
        SamplerDecode.rem_P, SamplerDecode.from_qm31_total]
    simp [queriesFinish, hr, pairFinish, queryFinishValue, queryError,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      index, total, aspis_r1_cost_probe.trace.value]


/-- Full value refinement: successful indices and continuation state agree;
clean exhaustion maps to Transcript and retains the absorbed state. -/
theorem queries_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (s : State) (row : U8) (bounded : row.val<96) (payload : Slice U8) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    ∃ r st,
      aspis_r1_cost_probe.transcript.Transcript.queries (dig H) ⟨bytesOf s,()⟩ row payload =
        .ok (queryFinishValue (bytesOf a) r (bytesOf st)) ∧
      QueryScan.finishValue r = some (Q22SamplerProgram.challengeRun H a).2.1 ∧
      st = (Q22SamplerProgram.challengeRun H a).2.2 := by
  dsimp only
  let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
    (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
  obtain ⟨r,st,he,hr,hs⟩ := pairs_model contract H a
  refine ⟨r,st,?_,hr,hs⟩
  rw [(queries_byte_behavior H s row bounded payload).1]
  apply queriesFinish_exact
  exact he

theorem queries_deployed_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (row : U8) (bounded : row.val<96) (payload : Slice U8) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    ∃ r st,
      aspis_r1_cost_probe.transcript.Transcript.queries
        SolanaDigest.Insts.Aspis_coreDigestDigest32 ⟨bytesOf s,()⟩ row payload =
        .ok (queryFinishValue (bytesOf a) r (bytesOf st)) ∧
      QueryScan.finishValue r = some (Q22SamplerProgram.challengeRun H a).2.1 ∧
      st = (Q22SamplerProgram.challengeRun H a).2.2 := by
  rw [solana_instance_eq H runtime]
  exact queries_model contract H s row bounded payload

#print axioms QueryPairs.finish_exact
#print axioms QueryPairs.pairs_model
#print axioms queriesFinish_exact
#print axioms queries_model
#print axioms queries_deployed_model
end AspisRefine.Transcript
