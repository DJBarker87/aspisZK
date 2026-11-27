import AspisDigDecodeK
import AspisDigSemanticFinishValues

set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

 theorem verify_finish_claim_fields (H : Oracle) (pub : Semantic.EmittedPublic)
    (p : r1_wire.Prefix) (t : T)
    (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_finish_unobserved (dig H) pub p t challenges = .ok (.Ok sem)) :
    ∃ claims vr25 extra vr26 before,
      r1_semantic.claims p = .ok (.Ok claims) ∧
      r1_wire.Prefix.validated_record p 25#u8 = .ok (.Ok vr25) ∧
      r1_wire.ValidatedRecord.decode_k 29#usize vr25 87#usize = .ok (.Ok extra) ∧
      r1_wire.Prefix.validated_record p 26#u8 = .ok (.Ok vr26) ∧
      r1_wire.ValidatedRecord.decode_k 29#usize vr26 0#usize = .ok (.Ok before) ∧
      sem.claims = claims ∧ sem.extra = extra ∧ sem.before_z1 = before := by
  unfold r1_semantic.verify_finish_unobserved at h
  obtain ⟨r0,hs,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r0 with
  | Err e =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
  | Ok state1 =>
    try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
    rcases state1 with ⟨running,alpha,t1⟩
    try simp only [uncurry] at h
    obtain ⟨r1,hclaims,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r1 with
    | Err e =>
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
    | Ok claims =>
      try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
      obtain ⟨r2,_,h⟩ := Relation.bind_ok_inv _ _ _ h
      obtain ⟨r3,_,h⟩ := Relation.bind_ok_inv _ _ _ h
      cases r3 with
      | Err e =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
      | Ok terminal =>
        try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
        obtain ⟨a,_,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨a1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨a2,_,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨q,_,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨mask,_,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨r4,hr4,h⟩ := Relation.bind_ok_inv _ _ _ h
        cases r4 with
        | Err e =>
          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
        | Ok vr25 =>
          try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
          obtain ⟨r5,hextra,h⟩ := Relation.bind_ok_inv _ _ _ h
          cases r5 with
          | Err e =>
            simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
          | Ok extra =>
            try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
            obtain ⟨q1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨q2,_,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨q3,_,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨masked,_,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨b,_,h⟩ := Relation.bind_ok_inv _ _ _ h
            split at h
            · have he := Result.ok_injective h
              cases he
            ·
              obtain ⟨before,_,h⟩ := Relation.bind_ok_inv _ _ _ h
              try simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
              obtain ⟨⟨r6,t2⟩,hc25,h⟩ := Relation.bind_ok_inv _ _ _ h
              cases r6 with
              | Err e =>
                simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
              | Ok z0 =>
                try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                obtain ⟨r7,hr7,h⟩ := Relation.bind_ok_inv _ _ _ h
                cases r7 with
                | Err e =>
                  simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                | Ok vr26 =>
                  try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                  obtain ⟨r8,hbefore,h⟩ := Relation.bind_ok_inv _ _ _ h
                  cases r8 with
                  | Err e =>
                    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                  | Ok before_z1 =>
                    try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                    try simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
                    obtain ⟨⟨r9,t3⟩,hc26,h⟩ := Relation.bind_ok_inv _ _ _ h
                    cases r9 with
                    | Err e =>
                      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                    | Ok z1 =>
                      try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                      obtain ⟨b1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                      split at h
                      · have he := Result.ok_injective h
                        cases he
                      ·
                        obtain ⟨r10,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                        cases r10 with
                        | Err e =>
                          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                        | Ok raw =>
                          try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                          obtain ⟨r11,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                          obtain ⟨a3,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                          have he := core.result.Result.Ok.inj (Result.ok_injective h)
                          cases he
                          exact ⟨claims,vr25,extra,vr26,before_z1,hclaims,hr4,hextra,hr7,hbefore,rfl,rfl,rfl⟩

#print axioms verify_finish_claim_fields
end AspisRefine.SemanticTranscript
end
