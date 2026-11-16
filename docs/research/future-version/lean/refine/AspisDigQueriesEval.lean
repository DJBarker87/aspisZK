import AspisDigQueriesModel

set_option autoImplicit false
namespace AspisRefine.Transcript
open Aeneas Aeneas.Std AspisX1
open AspisV8R19 AspisV8R19.SourceDuplexStep
open QueryPairs

def queryValue (r : core.result.Result Indices aspis_r1_cost_probe.verifier.Error) :
    core.result.Result (List Nat) aspis_r1_cost_probe.verifier.Error :=
  match r with | .Ok xs => .Ok (xs.val.map UScalar.val) | .Err e => .Err e

def modelQueryValue (a : State) (v : Except Nat (List Nat) × State) :
    core.result.Result (List Nat) aspis_r1_cost_probe.verifier.Error × T :=
  match v.1 with
  | .ok xs => (.Ok xs,⟨bytesOf v.2,()⟩)
  | .error _ => (.Err .Transcript,⟨bytesOf a,()⟩)

/-- Direct equality to the existing oracle program's evaluated value. The
public error erases the scanner count, exactly as Rust map_err does. -/
theorem queries_eval_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (s : State) (row : U8) (bounded : row.val<96) (payload : Slice U8) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    (do let (r,t) ← aspis_r1_cost_probe.transcript.Transcript.queries (dig H) ⟨bytesOf s,()⟩ row payload
        Result.ok (queryValue r,t)) =
      .ok (modelQueryValue a
        (MemoizedProgramLaw.eval H (Q22SamplerProgram.challengeProgram a)).2) := by
  dsimp only
  obtain ⟨r,st,he,hr,hs⟩ := queries_model contract H s row bounded payload
  rw [he, Q22SamplerProgram.challenge_exact]
  simp only [bind_tc_eq,bind_ok]
  cases r with
  | Ok xs =>
    simp only [QueryScan.finishValue, Option.some.injEq] at hr
    simp [queryFinishValue,queryValue,modelQueryValue,←hr,hs]
  | Err e =>
    cases e <;> simp only [QueryScan.finishValue, Option.some.injEq, reduceCtorEq] at hr
    simp [queryFinishValue,queryValue,modelQueryValue,←hr]

theorem queries_eval_deployed_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (row : U8) (bounded : row.val<96) (payload : Slice U8) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    (do let (r,t) ← aspis_r1_cost_probe.transcript.Transcript.queries
          SolanaDigest.Insts.Aspis_coreDigestDigest32 ⟨bytesOf s,()⟩ row payload
        Result.ok (queryValue r,t)) =
      .ok (modelQueryValue a
        (MemoizedProgramLaw.eval H (Q22SamplerProgram.challengeProgram a)).2) := by
  rw [solana_instance_eq H runtime]
  exact queries_eval_model contract H s row bounded payload

#print axioms queries_eval_model
#print axioms queries_eval_deployed_model
end AspisRefine.Transcript
