import AspisSemanticSumcheckRound
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
attribute [local irreducible] r1_semantic.semantic_round
/-- The actual ten source calls, retaining every intermediate native state.
No field equation, polynomial reader, or model terminal is assumed. -/
theorem semantic_rounds_arithmetic_source (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (running : aspis_core.field.QM31) (alpha : Array aspis_core.field.QM31 10#usize)
    (h : r1_semantic.semantic_rounds (dig H) p t = .ok (.Ok (running,alpha,out))) :
    ∃ vr init, ∃ (rs : Fin 11 → aspis_core.field.QM31)
      (arrays : Fin 11 → Array aspis_core.field.QM31 10#usize) (states : Fin 11 → T),
      r1_wire.Prefix.validated_record p 14#u8 = .ok (.Ok vr) ∧
      r1_wire.ValidatedRecord.decode_k 1#usize vr 0#usize = .ok (.Ok init) ∧
      Array.index_usize init 0#usize = .ok (rs 0) ∧
      arrays 0 = Array.repeat 10#usize aspis_core.field.QM31.ZERO ∧ states 0 = t ∧
      rs 10 = running ∧ arrays 10 = alpha ∧ states 10 = out ∧
      ∀ j : Fin 10, r1_semantic.semantic_round (dig H) p (states j.castSucc)
        (arrays j.castSucc) (rs j.castSucc) (Usize.ofNat j.val (by have := j.isLt; scalar_tac)) =
          .ok (.Ok (rs j.succ,arrays j.succ,states j.succ)) := by
  unfold r1_semantic.semantic_rounds at h
  simp only [lift,bind_tc_eq,bind_ok] at h
  obtain ⟨r,hvr,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok vr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
    obtain ⟨r1,hinit,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
      obtain ⟨r0,hr0,h⟩ := Relation.bind_ok_inv _ _ _ h
      obtain ⟨r2,hs0,h⟩ := Relation.bind_ok_inv _ _ _ h
      cases r2 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok val0 =>
        rcases val0 with ⟨running0,a0,t1⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h

        obtain ⟨r3,hs1,h⟩ := Relation.bind_ok_inv _ _ _ h
        cases r3 with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok val1 =>
          rcases val1 with ⟨running1,a1,t2⟩
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h

          obtain ⟨r4,hs2,h⟩ := Relation.bind_ok_inv _ _ _ h
          cases r4 with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at h
          | Ok val2 =>
            rcases val2 with ⟨running2,a2,t3⟩
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h

            obtain ⟨r5,hs3,h⟩ := Relation.bind_ok_inv _ _ _ h
            cases r5 with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
            | Ok val3 =>
              rcases val3 with ⟨running3,a3,t4⟩
              simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h

              obtain ⟨r6,hs4,h⟩ := Relation.bind_ok_inv _ _ _ h
              cases r6 with
              | Err e =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok val4 =>
                rcases val4 with ⟨running4,a4,t5⟩
                simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h

                obtain ⟨r7,hs5,h⟩ := Relation.bind_ok_inv _ _ _ h
                cases r7 with
                | Err e =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at h
                | Ok val5 =>
                  rcases val5 with ⟨running5,a5,t6⟩
                  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h

                  obtain ⟨r8,hs6,h⟩ := Relation.bind_ok_inv _ _ _ h
                  cases r8 with
                  | Err e =>
                    simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at h
                  | Ok val6 =>
                    rcases val6 with ⟨running6,a6,t7⟩
                    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h

                    obtain ⟨r9,hs7,h⟩ := Relation.bind_ok_inv _ _ _ h
                    cases r9 with
                    | Err e =>
                      simp [core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at h
                    | Ok val7 =>
                      rcases val7 with ⟨running7,a7,t8⟩
                      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h

                      obtain ⟨r10,hs8,h⟩ := Relation.bind_ok_inv _ _ _ h
                      cases r10 with
                      | Err e =>
                        simp [core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame] at h
                      | Ok val8 =>
                        rcases val8 with ⟨running8,a8,t9⟩
                        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h

                        obtain ⟨r11,hs9,h⟩ := Relation.bind_ok_inv _ _ _ h
                        cases r11 with
                        | Err e =>
                          simp [core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at h
                        | Ok val9 =>
                          rcases val9 with ⟨running9,a9,t10⟩
                          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h

                          have he : (running9,a9,t10)=(running,alpha,out) := core.result.Result.Ok.inj (Result.ok_injective h)
                          refine ⟨vr,val,![r0,running0,running1,running2,running3,running4,running5,running6,running7,running8,running9],![Array.repeat 10#usize aspis_core.field.QM31.ZERO,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9],![t,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10],hvr,hinit,hr0,rfl,rfl,?_,?_,?_,?_⟩
                          · exact congrArg Prod.fst he
                          · exact congrArg (fun x => x.2.1) he
                          · exact congrArg (fun x => x.2.2) he
                          · intro j
                            fin_cases j
                            · exact hs0
                            · exact hs1
                            · exact hs2
                            · exact hs3
                            · exact hs4
                            · exact hs5
                            · exact hs6
                            · exact hs7
                            · exact hs8
                            · exact hs9

#print axioms semantic_rounds_arithmetic_source
end AspisRefine.SemanticTranscript
end
