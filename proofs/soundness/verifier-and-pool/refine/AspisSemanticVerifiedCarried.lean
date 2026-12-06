import AspisSemanticCarriedFields
import AspisDigClaimsFields
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

/-- All six carried semantic fields are retained through the actual public
verifier entry, with the actual parsed Prefix and successful record decodes. -/
theorem verified_carried_fields (H : Oracle) (pub : Semantic.EmittedPublic)
    (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_unobserved (dig H) pub bytes ()=.ok (.Ok sem)) :
    ∃ (p : r1_wire.Prefix) (t : T) (challenges : aspis_core.state_only_prefix.r0.Challenges),
      r1_wire.Prefix.parse bytes=.ok (.Ok p) ∧
    ∃ running alpha t1 claims vr25 extra vr26 before z0 z1 raw c2,
      r1_semantic.semantic_rounds (dig H) p t=.ok (.Ok (running,alpha,t1)) ∧
      r1_semantic.claims p = .ok (.Ok claims) ∧
      r1_wire.Prefix.validated_record p 25#u8 = .ok (.Ok vr25) ∧
      r1_wire.ValidatedRecord.decode_k 29#usize vr25 87#usize = .ok (.Ok extra) ∧
      r1_wire.Prefix.validated_record p 26#u8 = .ok (.Ok vr26) ∧
      r1_wire.ValidatedRecord.decode_k 29#usize vr26 0#usize = .ok (.Ok before) ∧
      r1_wire.Prefix.payload p 2#u8=.ok (.Ok raw) ∧
      (∃ converted, core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 raw=.ok converted ∧
        core.result.Result.unwrap core.fmt.DebugTryFromSliceError converted=.ok c2) ∧
      sem.claims = claims ∧ sem.extra = extra ∧ sem.before_z1 = before ∧
      sem.roots=Array.make 2#usize [p.c1_root,c2] ∧ sem.alpha=alpha ∧
      sem.z=Array.make 2#usize [z0,z1] ∧ sem.challenges=challenges := by
  obtain ⟨p,t,challenges,hp,hf⟩ := verified_finish_source H pub bytes sem h
  exact ⟨p,t,challenges,hp,verify_finish_carried_fields H pub p t challenges sem hf⟩

#print axioms verified_carried_fields
end AspisRefine.SemanticTranscript
end
