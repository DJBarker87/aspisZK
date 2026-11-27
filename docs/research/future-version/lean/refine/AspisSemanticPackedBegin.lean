import AspisSemanticBeginDomains
import AspisSemanticVerifiedBegin
import AspisSemanticCarriedFields
import AspisDigPackedValues
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- The accepted constructor retains exactly its actual initial challenges. -/
theorem verify_finish_challenges (H : Oracle) (pub : Semantic.EmittedPublic)
    (p : r1_wire.Prefix) (t : T) (c : aspis_core.state_only_prefix.r0.Challenges)
    (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_finish_unobserved (dig H) pub p t c=.ok (.Ok sem)) :
    sem.challenges=c := by
  obtain ⟨running,alpha,t1,claims,vr25,extra,vr26,before,z0,z1,raw,c2,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,ec⟩ := verify_finish_carried_fields H pub p t c sem h
  exact ec

/-- Initial challenge values at the exact packed parser's prefix. Canonicality,
begin success and the finish call all come from the accepted semantic source. -/
theorem packed_begin_record_values
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub=.ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hverify : r1_semantic.verify_unobserved (dig H) pub source.1.semantic ()=.ok (.Ok sem)) :
    ∃ initial t,
      r1_wire.begin (dig H) source.2 initial=.ok (.Ok sem.challenges,t) ∧
      r1_semantic.verify_finish_unobserved (dig H) pub source.2 t sem.challenges=.ok (.Ok sem) ∧
      ∀ j : Fin 15, CanonQM31 (beginChallengeAt sem.challenges j) ∧
        absQM31 (beginChallengeAt sem.challenges j)=R0P.SemSource.qm31Sample
          (recordChallenge H source.2 j.val
            (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
              (Messages.rootState (codecModelBytes proof))))) := by
  have path := (Parser.packed_buffered_path_iff ContractNe proof source).mp hsource
  have root := Parser.packed_parse_path_root ContractNe proof source path
  have hroot : FinalRows.stateOfBytes source.2.c1_root=Messages.rootState (codecModelBytes proof) := by
    apply Messages.root_state_of_bytes
    exact root
  obtain ⟨_,_,encoded,compactY1,semanticOut,y1Out,semantic,y1,
    _,_,_,_,_,_,_,hparse⟩ := path
  obtain ⟨p,initial,t,c,hp,hpublic,hbegin,hfinish⟩ := verified_begin_source H pub source.1.semantic sem hverify
  rw [hparse] at hp
  have ep : source.2=p := core.result.Result.Ok.inj (Result.ok_injective hp)
  subst p
  have ech := verify_finish_challenges H pub source.2 t c sem hfinish
  rw [← ech] at hbegin hfinish
  have cv := begin_challenge_record_values H source.2 initial t sem.challenges hbegin
  have einitial : initial=
      (⟨bytesOf (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
        (FinalRows.stateOfBytes source.2.c1_root))),(),0#u8⟩ : T) :=
    core.result.Result.Ok.inj (Result.ok_injective
      (hpublic.symm.trans (public_transcript_value H pub mpub source.2.c1_root hpub)))
  rw [einitial] at cv
  simp only [FinalRows.state_roundtrip] at cv
  rw [hroot] at cv
  exact ⟨initial,t,hbegin,hfinish,cv⟩

#print axioms verify_finish_challenges
#print axioms packed_begin_record_values
end AspisRefine.SemanticTranscript
end
