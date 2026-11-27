import AspisDigSemanticFinishState
import AspisDigPublicState

/-! Complete native semantic producer state, before the opening reseed.
No model matching-data reader or semantic arithmetic equality is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

def semanticRows : List U8 := beginRows ++ roundRows ++ [25#u8,26#u8]

attribute [local irreducible] r1_wire.begin r1_semantic.verify_finish_unobserved
  r1_semantic.public_transcript prefixStep next

/-- Every successful actual semantic verifier has precisely the native record
schedule's state, starting at its actual public transcript result. -/
theorem verified_state (H : Oracle) (pub : Semantic.EmittedPublic)
    (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_unobserved (dig H) pub bytes () = .ok (.Ok sem)) :
    ∃ p : r1_wire.Prefix, ∃ initial : T,
      r1_wire.Prefix.parse bytes = .ok (.Ok p) ∧
      r1_semantic.public_transcript (dig H) pub () p.c1_root = .ok (.Ok initial) ∧
      sem.transcript = semanticRows.foldl (prefixStep H p) initial := by
  unfold r1_semantic.verify_unobserved at h
  obtain ⟨r,hparse,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok p =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
    obtain ⟨r,hpub,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok initial =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
      obtain ⟨⟨r,t⟩,hb,h⟩ := Relation.bind_ok_inv _ _ _ h
      cases r with
      | Err e =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok challenges =>
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
        have ht := begin_success H p initial t challenges hb
        have he := verify_finish_success H pub p t challenges sem h
        refine ⟨p,initial,hparse,hpub,?_⟩
        rw [he,ht]
        simp only [semanticRows,List.foldl_append,List.foldl]

/-- Checked public abstraction now supplies the exact initializer, rather
than a state-origin or public-byte equation supplied as a hypothesis. -/
theorem verified_public_state (H : Oracle) (pub : Semantic.EmittedPublic)
    (mpub : Semantic.ModelPublic) (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (h : r1_semantic.verify_unobserved (dig H) pub bytes () = .ok (.Ok sem)) :
    ∃ p : r1_wire.Prefix,
      r1_wire.Prefix.parse bytes = .ok (.Ok p) ∧
      sem.transcript = semanticRows.foldl (prefixStep H p)
        ⟨bytesOf (H (AspisR1.RawTranscriptFrameBytes.publicInit mpub.pubBytes
          (FinalRows.stateOfBytes p.c1_root))),(),0#u8⟩ := by
  obtain ⟨p,initial,hparse,hi,hs⟩ := verified_state H pub bytes sem h
  rw [public_transcript_value H pub mpub p.c1_root hpub] at hi
  have he := core.result.Result.Ok.inj (Result.ok_injective hi)
  exact ⟨p,hparse,by rw [← he] at hs; exact hs⟩

#print axioms verified_state
#print axioms verified_public_state
end AspisRefine.SemanticTranscript
end
