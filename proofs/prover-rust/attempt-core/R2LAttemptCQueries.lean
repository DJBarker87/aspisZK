import R2LAttemptCQueryResult

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

/-- Bind congruence treats the sampler result as opaque data. In particular,
it never unfolds the eight-block sampler to compare its two continuations. -/
theorem query_bind_congr {A B : Type} (out : Result A)
    (f g : A → Result B) (equal : ∀ a, f a = g a) :
    (out >>= f) = (out >>= g) := by
  exact congrArg (fun k => out >>= k) (funext equal)

/-- Typed arrays discharge each reached mutable-array readback. -/
theorem query_set_self {A : Type} [Inhabited A] {n : Usize}
    (a : Array A n) (i : Usize) (x : A) (hi : i.val < n.val) :
    (a.set i x)[i.val]! = x := by
  exact Array.getElem!_Nat_set_eq a i i.val x
    ⟨rfl, by simpa only [Array.length, Array.property] using hi⟩

/-- The exact eager read schedule: even early query success uses all eight
block/ratchet pairs. The sampler later selects a possibly earlier ratchet. -/
def queryPairsProgram {H : Type} (self : transcript.Transcript H)
    (row : U8) (payload : Slice U8) :
    DigestReadProgram ((Array (Array U8 32#usize) 8#usize) ×
      (Array (Array U8 32#usize) 8#usize) × transcript.Transcript H) :=
  .read 0 .absorb (transcriptAbsorbFrame self row payload) fun absorbed =>
  .read 1 .block (semanticOutputFrame absorbed 1#u8) fun b0 =>
  .read 2 .ratchet (semanticOutputFrame absorbed 2#u8) fun s0 =>
  .read 3 .block (semanticOutputFrame s0 1#u8) fun b1 =>
  .read 4 .ratchet (semanticOutputFrame s0 2#u8) fun s1 =>
  .read 5 .block (semanticOutputFrame s1 1#u8) fun b2 =>
  .read 6 .ratchet (semanticOutputFrame s1 2#u8) fun s2 =>
  .read 7 .block (semanticOutputFrame s2 1#u8) fun b3 =>
  .read 8 .ratchet (semanticOutputFrame s2 2#u8) fun s3 =>
  .read 9 .block (semanticOutputFrame s3 1#u8) fun b4 =>
  .read 10 .ratchet (semanticOutputFrame s3 2#u8) fun s4 =>
  .read 11 .block (semanticOutputFrame s4 1#u8) fun b5 =>
  .read 12 .ratchet (semanticOutputFrame s4 2#u8) fun s5 =>
  .read 13 .block (semanticOutputFrame s5 1#u8) fun b6 =>
  .read 14 .ratchet (semanticOutputFrame s5 2#u8) fun s6 =>
  .read 15 .block (semanticOutputFrame s6 1#u8) fun b7 =>
  .read 16 .ratchet (semanticOutputFrame s6 2#u8) fun s7 =>
  let blocks := Array.repeat 8#usize (Array.repeat 32#usize 0#u8)
  let blocks := blocks.set 0#usize b0
  let blocks := blocks.set 1#usize b1
  let blocks := blocks.set 2#usize b2
  let blocks := blocks.set 3#usize b3
  let blocks := blocks.set 4#usize b4
  let blocks := blocks.set 5#usize b5
  let blocks := blocks.set 6#usize b6
  let blocks := blocks.set 7#usize b7
  let advances := Array.repeat 8#usize (Array.repeat 32#usize 0#u8)
  let advances := advances.set 0#usize s0
  let advances := advances.set 1#usize s1
  let advances := advances.set 2#usize s2
  let advances := advances.set 3#usize s3
  let advances := advances.set 4#usize s4
  let advances := advances.set 5#usize s5
  let advances := advances.set 6#usize s6
  let advances := advances.set 7#usize s7
  .done (blocks, advances, { self with state := absorbed })

/-- Complete source-result equation; all digest, sampler and conversion
failures remain. Array access bounds are discharged from the fixed eight slots. -/
theorem transcript_queries_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : transcript.Transcript H) (row : U8) (payload : Slice U8) :
    transcript.Transcript.queries dg self row payload = (do
      let (blocks, advances, self1) ← (queryPairsProgram self row payload).run dg self.hash
      let r ← aspis_core.r0_transcript.queries_from_pairs blocks advances
      queryResult self1 r) := by
  unfold transcript.Transcript.queries
  simp only [lift, bind_ok]
  simp! only [transcript_query_continue dg]
  simp! only [transcript_absorb_spec, transcriptAbsorbProgram,
    queryPairsProgram, DigestReadProgram.run, semanticOutputFrame,
    lift, bind_tc_eq, bind_ok, Std.bind_assoc]
  apply congrArg (fun f => dg.digest self.hash (transcriptAbsorbFrame self row payload) >>= f)
  funext absorbed
  simp! (disch := decide) only [guard_index_mut_ok, guard_update_ok,
    I2.idx_ok29, query_set_self, bind_tc_eq, bind_ok, Std.bind_assoc]
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame absorbed 1#u8) >>= f)
  funext b0
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame absorbed 2#u8) >>= f)
  funext s0
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s0 1#u8) >>= f)
  funext b1
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s0 2#u8) >>= f)
  funext s1
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s1 1#u8) >>= f)
  funext b2
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s1 2#u8) >>= f)
  funext s2
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s2 1#u8) >>= f)
  funext b3
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s2 2#u8) >>= f)
  funext s3
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s3 1#u8) >>= f)
  funext b4
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s3 2#u8) >>= f)
  funext s4
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s4 1#u8) >>= f)
  funext b5
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s4 2#u8) >>= f)
  funext s5
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s5 1#u8) >>= f)
  funext b6
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s5 2#u8) >>= f)
  funext s6
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s6 1#u8) >>= f)
  funext b7
  apply congrArg (fun f => dg.digest self.hash (semanticOutputFrame s6 2#u8) >>= f)
  funext s7
  apply query_bind_congr
  intro r
  cases r with
  | Err e =>
    simp only [queryResult, core.result.Result.map_err,
      transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError,
      transcript_query_error_spec, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_eq, bind_ok]
  | Ok pair =>
    rcases pair with ⟨q, state⟩
    simp! only [queryResult, queryTrace, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, trace.value, bind_tc_eq, bind_ok, Std.bind_assoc]
    rfl

#print axioms query_bind_congr
#print axioms query_set_self
#print axioms transcript_queries_spec
end PTOP.R2L.C
end
