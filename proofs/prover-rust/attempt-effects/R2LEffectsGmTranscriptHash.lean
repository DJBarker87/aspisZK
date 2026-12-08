import R2LEffectsGmTranscriptQueries

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem bind_result_program {A B C : Type} (oracle : Hash)
    (m : Result A) (f : A → Result B) (k : A → Program Bytes State (Result C))
    (next : B → Program Bytes State (Result C))
    (h : ∀ a, Aeneas.Std.bind (f a) (fun b => (eval oracle (next b)).2) =
      (eval oracle (k a)).2) :
    Aeneas.Std.bind (Aeneas.Std.bind m f) (fun b => (eval oracle (next b)).2) =
      (eval oracle (resultProgram m k)).2 := by
  rw [Std.bind_assoc, result_program_eval]
  exact effect_bind_congr m _ _ h

theorem transcript_new_hash (oracle : Hash) (a : Array U8 32#usize) (variant : transport.Variant)
    (t : transcript.Transcript Hash)
    (h : transcript.Transcript.new oracleDigest oracle a variant = ok t) :
    t.hash = oracle := by
  unfold transcript.Transcript.new at h
  obtain ⟨tag, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  rfl

theorem transcript_scalar_hash (oracle : Hash) (t : transcript.Transcript Hash)
    (ht : t.hash = oracle) (row : U8) (payload : Slice U8) (nonzero : Bool)
    (v : aspis_core.field.wide_exact.WideExact) (t1 : transcript.Transcript Hash)
    (h : transcript.Transcript.scalar oracleDigest t row payload nonzero = ok (v, t1)) :
    t1.hash = oracle := by
  unfold transcript.Transcript.scalar transcript.Transcript.block transcript.Transcript.absorb at h
  simp only [lift, oracleDigest, trace.value, bind_tc_eq, bind_ok, Std.bind_assoc] at h
  obtain ⟨out, _, h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact ht

theorem transcript_queries_hash (oracle : Hash) (t : transcript.Transcript Hash)
    (ht : t.hash = oracle) (row : U8) (payload : Slice U8)
    (r : core.result.Result (Array U32 22#usize) verifier.Error) (t1 : transcript.Transcript Hash)
    (h : transcript.Transcript.queries oracleDigest t row payload = ok (r, t1)) :
    t1.hash = oracle := by
  rw [transcript_queries_eq_body] at h
  obtain ⟨self1, hs1, h⟩ := I1.bind_returns _ _ _ h
  have hself1 : self1.hash = oracle := by
    unfold transcript.Transcript.absorb at hs1
    simp only [lift, oracleDigest, bind_tc_eq, bind_ok] at hs1
    cases Result.ok_injective hs1
    exact ht
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨im, _, h⟩ := I1.bind_returns _ _ _ h
  rcases im with ⟨_, index_mut_back⟩
  dsimp only at h
  unfold queriesBody at h
  repeat (obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h)
  clear * - h hself1
  split at h
  next val =>
    rcases val with ⟨q, state7⟩
    repeat (obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h)
    cases Result.ok_injective h
    exact hself1
  next _ =>
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    exact hself1

#print axioms transcript_new_hash
#print axioms transcript_scalar_hash
#print axioms transcript_queries_hash

end PTOP.R2L.Gm
end
