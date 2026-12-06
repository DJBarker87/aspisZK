import AspisDigSemanticRoundState

/-! State projection of the ten successful emitted semantic rounds. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local irreducible] r1_semantic.semantic_round prefixStep next

def roundRows : List U8 :=
  [15#u8,16#u8,17#u8,18#u8,19#u8,20#u8,21#u8,22#u8,23#u8,24#u8]

/-- State projection of the actual ten semantic-round calls. Boundary and
arithmetic failures remain in the source success antecedent. -/
theorem semantic_rounds_success (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (running : aspis_core.field.QM31) (alpha : Array aspis_core.field.QM31 10#usize)
    (h : r1_semantic.semantic_rounds (dig H) p t = .ok (.Ok (running,alpha,out))) :
    out = roundRows.foldl (prefixStep H p) t := by
  unfold r1_semantic.semantic_rounds at h
  simp only [lift,bind_tc_eq,bind_ok] at h
  obtain ⟨r,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok vr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
    obtain ⟨r1,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
      obtain ⟨r0,_,h⟩ := Relation.bind_ok_inv _ _ _ h
      obtain ⟨r2,hs0,h⟩ := Relation.bind_ok_inv _ _ _ h
      cases r2 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok val0 =>
        rcases val0 with ⟨running0,a0,t1⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
        have et0 := semantic_round_success H p t t1 (Array.repeat 10#usize aspis_core.field.QM31.ZERO) a0 r0 running0 0#usize hs0
        rw [show U8.wrapping_add 15#u8 (UScalar.cast .U8 0#usize) = 15#u8 from by
          apply UScalar.val_eq_imp
          rw [semantic_round_row 0#usize (by decide)]
          rfl] at et0
        obtain ⟨r3,hs1,h⟩ := Relation.bind_ok_inv _ _ _ h
        cases r3 with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok val1 =>
          rcases val1 with ⟨running1,a1,t2⟩
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
          have et1 := semantic_round_success H p t1 t2 (a0) a1 running0 running1 1#usize hs1
          rw [show U8.wrapping_add 15#u8 (UScalar.cast .U8 1#usize) = 16#u8 from by
            apply UScalar.val_eq_imp
            rw [semantic_round_row 1#usize (by decide)]
            rfl] at et1
          obtain ⟨r4,hs2,h⟩ := Relation.bind_ok_inv _ _ _ h
          cases r4 with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at h
          | Ok val2 =>
            rcases val2 with ⟨running2,a2,t3⟩
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
            have et2 := semantic_round_success H p t2 t3 (a1) a2 running1 running2 2#usize hs2
            rw [show U8.wrapping_add 15#u8 (UScalar.cast .U8 2#usize) = 17#u8 from by
              apply UScalar.val_eq_imp
              rw [semantic_round_row 2#usize (by decide)]
              rfl] at et2
            obtain ⟨r5,hs3,h⟩ := Relation.bind_ok_inv _ _ _ h
            cases r5 with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
            | Ok val3 =>
              rcases val3 with ⟨running3,a3,t4⟩
              simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
              have et3 := semantic_round_success H p t3 t4 (a2) a3 running2 running3 3#usize hs3
              rw [show U8.wrapping_add 15#u8 (UScalar.cast .U8 3#usize) = 18#u8 from by
                apply UScalar.val_eq_imp
                rw [semantic_round_row 3#usize (by decide)]
                rfl] at et3
              obtain ⟨r6,hs4,h⟩ := Relation.bind_ok_inv _ _ _ h
              cases r6 with
              | Err e =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok val4 =>
                rcases val4 with ⟨running4,a4,t5⟩
                simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
                have et4 := semantic_round_success H p t4 t5 (a3) a4 running3 running4 4#usize hs4
                rw [show U8.wrapping_add 15#u8 (UScalar.cast .U8 4#usize) = 19#u8 from by
                  apply UScalar.val_eq_imp
                  rw [semantic_round_row 4#usize (by decide)]
                  rfl] at et4
                obtain ⟨r7,hs5,h⟩ := Relation.bind_ok_inv _ _ _ h
                cases r7 with
                | Err e =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at h
                | Ok val5 =>
                  rcases val5 with ⟨running5,a5,t6⟩
                  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
                  have et5 := semantic_round_success H p t5 t6 (a4) a5 running4 running5 5#usize hs5
                  rw [show U8.wrapping_add 15#u8 (UScalar.cast .U8 5#usize) = 20#u8 from by
                    apply UScalar.val_eq_imp
                    rw [semantic_round_row 5#usize (by decide)]
                    rfl] at et5
                  obtain ⟨r8,hs6,h⟩ := Relation.bind_ok_inv _ _ _ h
                  cases r8 with
                  | Err e =>
                    simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at h
                  | Ok val6 =>
                    rcases val6 with ⟨running6,a6,t7⟩
                    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
                    have et6 := semantic_round_success H p t6 t7 (a5) a6 running5 running6 6#usize hs6
                    rw [show U8.wrapping_add 15#u8 (UScalar.cast .U8 6#usize) = 21#u8 from by
                      apply UScalar.val_eq_imp
                      rw [semantic_round_row 6#usize (by decide)]
                      rfl] at et6
                    obtain ⟨r9,hs7,h⟩ := Relation.bind_ok_inv _ _ _ h
                    cases r9 with
                    | Err e =>
                      simp [core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at h
                    | Ok val7 =>
                      rcases val7 with ⟨running7,a7,t8⟩
                      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
                      have et7 := semantic_round_success H p t7 t8 (a6) a7 running6 running7 7#usize hs7
                      rw [show U8.wrapping_add 15#u8 (UScalar.cast .U8 7#usize) = 22#u8 from by
                        apply UScalar.val_eq_imp
                        rw [semantic_round_row 7#usize (by decide)]
                        rfl] at et7
                      obtain ⟨r10,hs8,h⟩ := Relation.bind_ok_inv _ _ _ h
                      cases r10 with
                      | Err e =>
                        simp [core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame] at h
                      | Ok val8 =>
                        rcases val8 with ⟨running8,a8,t9⟩
                        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
                        have et8 := semantic_round_success H p t8 t9 (a7) a8 running7 running8 8#usize hs8
                        rw [show U8.wrapping_add 15#u8 (UScalar.cast .U8 8#usize) = 23#u8 from by
                          apply UScalar.val_eq_imp
                          rw [semantic_round_row 8#usize (by decide)]
                          rfl] at et8
                        obtain ⟨r11,hs9,h⟩ := Relation.bind_ok_inv _ _ _ h
                        cases r11 with
                        | Err e =>
                          simp [core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at h
                        | Ok val9 =>
                          rcases val9 with ⟨running9,a9,t10⟩
                          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
                          have et9 := semantic_round_success H p t9 t10 (a8) a9 running8 running9 9#usize hs9
                          rw [show U8.wrapping_add 15#u8 (UScalar.cast .U8 9#usize) = 24#u8 from by
                            apply UScalar.val_eq_imp
                            rw [semantic_round_row 9#usize (by decide)]
                            rfl] at et9
                          have he := Result.ok_injective h
                          have hout : t10 = out := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj he)).2).2
                          rw [← hout]
                          simp only [roundRows,List.foldl]
                          rw [et9, et8, et7, et6, et5, et4, et3, et2, et1, et0]

#print axioms semantic_round_success
#print axioms semantic_rounds_success
end AspisRefine.SemanticTranscript
end
