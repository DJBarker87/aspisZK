import AspisDigSemanticClaimFields

set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

 theorem verified_finish_source (H : Oracle) (pub : Semantic.EmittedPublic)
    (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_unobserved (dig H) pub bytes () = .ok (.Ok sem)) :
    ∃ p t challenges, r1_wire.Prefix.parse bytes = .ok (.Ok p) ∧
      r1_semantic.verify_finish_unobserved (dig H) pub p t challenges = .ok (.Ok sem) := by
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
        exact ⟨p,t,challenges,hparse,h⟩

#print axioms verified_finish_source
end AspisRefine.SemanticTranscript
end
