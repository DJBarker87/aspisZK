import AspisDigSemanticRecordState

/-! State-only projection of the successful emitted begin producer. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

def prefixStep (H : Oracle) (p : r1_wire.Prefix) (t : T) (row : U8) : T :=
  next H t row (recordAt p row)

def beginRows : List U8 :=
  [0#u8,1#u8,2#u8,3#u8,4#u8,5#u8,6#u8,7#u8,8#u8,9#u8,10#u8,11#u8,12#u8,13#u8,14#u8]

/-- State projection of the actual begin call: all fifteen row-order tests
and sampler returns are obtained from source success. -/
theorem begin_success (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (h : r1_wire.begin (dig H) p t = .ok (.Ok challenges,out)) :
    out = beginRows.foldl (prefixStep H p) t := by
  unfold r1_wire.begin at h
  simp only [bind_tc_eq,lift,bind_ok] at h
  obtain ⟨r0,hr0,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r0 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok vr0 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
    obtain ⟨⟨rr0,t1⟩,hs0,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases rr0 with
    | Err e =>
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok q0 =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
      have er0 := validated_record_success p 0#u8 vr0 hr0
      have et0 := (semantic_success H t t1 vr0 q0 hs0).2
      rw [er0] at et0
      change t1 = prefixStep H p t 0#u8 at et0
      obtain ⟨r1,hr1,h⟩ := Relation.bind_ok_inv _ _ _ h
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok vr1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
        obtain ⟨⟨rr1,t2⟩,hs1,h⟩ := Relation.bind_ok_inv _ _ _ h
        cases rr1 with
        | Err e =>
          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok q1 =>
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
          have er1 := validated_record_success p 1#u8 vr1 hr1
          have et1 := (semantic_success H t1 t2 vr1 q1 hs1).2
          rw [er1] at et1
          change t2 = prefixStep H p t1 1#u8 at et1
          obtain ⟨r2,hr2,h⟩ := Relation.bind_ok_inv _ _ _ h
          cases r2 with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at h
          | Ok vr2 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
            obtain ⟨⟨rr2,t3⟩,hs2,h⟩ := Relation.bind_ok_inv _ _ _ h
            cases rr2 with
            | Err e =>
              simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
            | Ok q2 =>
              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
              have er2 := validated_record_success p 2#u8 vr2 hr2
              have et2 := (semantic_success H t2 t3 vr2 q2 hs2).2
              rw [er2] at et2
              change t3 = prefixStep H p t2 2#u8 at et2
              obtain ⟨r3,hr3,h⟩ := Relation.bind_ok_inv _ _ _ h
              cases r3 with
              | Err e =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok vr3 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                obtain ⟨⟨rr3,t4⟩,hs3,h⟩ := Relation.bind_ok_inv _ _ _ h
                cases rr3 with
                | Err e =>
                  simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at h
                | Ok q3 =>
                  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                  have er3 := validated_record_success p 3#u8 vr3 hr3
                  have et3 := (semantic_success H t3 t4 vr3 q3 hs3).2
                  rw [er3] at et3
                  change t4 = prefixStep H p t3 3#u8 at et3
                  obtain ⟨mut4,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                  simp only [uncurry] at h
                  obtain ⟨r4,hr4,h⟩ := Relation.bind_ok_inv _ _ _ h
                  cases r4 with
                  | Err e =>
                    simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at h
                  | Ok vr4 =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                    obtain ⟨⟨rr4,t5⟩,hs4,h⟩ := Relation.bind_ok_inv _ _ _ h
                    cases rr4 with
                    | Err e =>
                      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at h
                    | Ok q4 =>
                      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                      have er4 := validated_record_success p 4#u8 vr4 hr4
                      have et4 := (semantic_success H t4 t5 vr4 q4 hs4).2
                      rw [er4] at et4
                      change t5 = prefixStep H p t4 4#u8 at et4
                      obtain ⟨mut5,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                      simp only [uncurry] at h
                      obtain ⟨r5,hr5,h⟩ := Relation.bind_ok_inv _ _ _ h
                      cases r5 with
                      | Err e =>
                        simp [core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame] at h
                      | Ok vr5 =>
                        simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                        obtain ⟨⟨rr5,t6⟩,hs5,h⟩ := Relation.bind_ok_inv _ _ _ h
                        cases rr5 with
                        | Err e =>
                          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at h
                        | Ok q5 =>
                          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                          have er5 := validated_record_success p 5#u8 vr5 hr5
                          have et5 := (semantic_success H t5 t6 vr5 q5 hs5).2
                          rw [er5] at et5
                          change t6 = prefixStep H p t5 5#u8 at et5
                          obtain ⟨mut6,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                          simp only [uncurry] at h
                          obtain ⟨r6,hr6,h⟩ := Relation.bind_ok_inv _ _ _ h
                          cases r6 with
                          | Err e =>
                            simp [core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                              core.convert.FromSame] at h
                          | Ok vr6 =>
                            simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                            obtain ⟨⟨rr6,t7⟩,hs6,h⟩ := Relation.bind_ok_inv _ _ _ h
                            cases rr6 with
                            | Err e =>
                              simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                core.convert.FromSame] at h
                            | Ok q6 =>
                              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                              have er6 := validated_record_success p 6#u8 vr6 hr6
                              have et6 := (semantic_success H t6 t7 vr6 q6 hs6).2
                              rw [er6] at et6
                              change t7 = prefixStep H p t6 6#u8 at et6
                              obtain ⟨mut7,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                              simp only [uncurry] at h
                              obtain ⟨r7,hr7,h⟩ := Relation.bind_ok_inv _ _ _ h
                              cases r7 with
                              | Err e =>
                                simp [core.result.Result.Insts.CoreOpsTry.branch,
                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                  core.convert.FromSame] at h
                              | Ok vr7 =>
                                simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                obtain ⟨⟨rr7,t8⟩,hs7,h⟩ := Relation.bind_ok_inv _ _ _ h
                                cases rr7 with
                                | Err e =>
                                  simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                    core.convert.FromSame] at h
                                | Ok q7 =>
                                  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                  have er7 := validated_record_success p 7#u8 vr7 hr7
                                  have et7 := (semantic_success H t7 t8 vr7 q7 hs7).2
                                  rw [er7] at et7
                                  change t8 = prefixStep H p t7 7#u8 at et7
                                  obtain ⟨mut8,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                                  simp only [uncurry] at h
                                  obtain ⟨r8,hr8,h⟩ := Relation.bind_ok_inv _ _ _ h
                                  cases r8 with
                                  | Err e =>
                                    simp [core.result.Result.Insts.CoreOpsTry.branch,
                                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                      core.convert.FromSame] at h
                                  | Ok vr8 =>
                                    simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                    obtain ⟨⟨rr8,t9⟩,hs8,h⟩ := Relation.bind_ok_inv _ _ _ h
                                    cases rr8 with
                                    | Err e =>
                                      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                        core.convert.FromSame] at h
                                    | Ok q8 =>
                                      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                      have er8 := validated_record_success p 8#u8 vr8 hr8
                                      have et8 := (semantic_success H t8 t9 vr8 q8 hs8).2
                                      rw [er8] at et8
                                      change t9 = prefixStep H p t8 8#u8 at et8
                                      obtain ⟨mut9,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                                      simp only [uncurry] at h
                                      obtain ⟨r9,hr9,h⟩ := Relation.bind_ok_inv _ _ _ h
                                      cases r9 with
                                      | Err e =>
                                        simp [core.result.Result.Insts.CoreOpsTry.branch,
                                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                          core.convert.FromSame] at h
                                      | Ok vr9 =>
                                        simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                        obtain ⟨⟨rr9,t10⟩,hs9,h⟩ := Relation.bind_ok_inv _ _ _ h
                                        cases rr9 with
                                        | Err e =>
                                          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                            core.convert.FromSame] at h
                                        | Ok q9 =>
                                          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                          have er9 := validated_record_success p 9#u8 vr9 hr9
                                          have et9 := (semantic_success H t9 t10 vr9 q9 hs9).2
                                          rw [er9] at et9
                                          change t10 = prefixStep H p t9 9#u8 at et9
                                          obtain ⟨mut10,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                                          simp only [uncurry] at h
                                          obtain ⟨r10,hr10,h⟩ := Relation.bind_ok_inv _ _ _ h
                                          cases r10 with
                                          | Err e =>
                                            simp [core.result.Result.Insts.CoreOpsTry.branch,
                                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                              core.convert.FromSame] at h
                                          | Ok vr10 =>
                                            simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                            obtain ⟨⟨rr10,t11⟩,hs10,h⟩ := Relation.bind_ok_inv _ _ _ h
                                            cases rr10 with
                                            | Err e =>
                                              simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                core.convert.FromSame] at h
                                            | Ok q10 =>
                                              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                              have er10 := validated_record_success p 10#u8 vr10 hr10
                                              have et10 := (semantic_success H t10 t11 vr10 q10 hs10).2
                                              rw [er10] at et10
                                              change t11 = prefixStep H p t10 10#u8 at et10
                                              obtain ⟨mut11,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                                              simp only [uncurry] at h
                                              obtain ⟨r11,hr11,h⟩ := Relation.bind_ok_inv _ _ _ h
                                              cases r11 with
                                              | Err e =>
                                                simp [core.result.Result.Insts.CoreOpsTry.branch,
                                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                  core.convert.FromSame] at h
                                              | Ok vr11 =>
                                                simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                                obtain ⟨⟨rr11,t12⟩,hs11,h⟩ := Relation.bind_ok_inv _ _ _ h
                                                cases rr11 with
                                                | Err e =>
                                                  simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                    core.convert.FromSame] at h
                                                | Ok q11 =>
                                                  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                                  have er11 := validated_record_success p 11#u8 vr11 hr11
                                                  have et11 := (semantic_success H t11 t12 vr11 q11 hs11).2
                                                  rw [er11] at et11
                                                  change t12 = prefixStep H p t11 11#u8 at et11
                                                  obtain ⟨mut12,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                                                  simp only [uncurry] at h
                                                  obtain ⟨r12,hr12,h⟩ := Relation.bind_ok_inv _ _ _ h
                                                  cases r12 with
                                                  | Err e =>
                                                    simp [core.result.Result.Insts.CoreOpsTry.branch,
                                                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                      core.convert.FromSame] at h
                                                  | Ok vr12 =>
                                                    simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                                    obtain ⟨⟨rr12,t13⟩,hs12,h⟩ := Relation.bind_ok_inv _ _ _ h
                                                    cases rr12 with
                                                    | Err e =>
                                                      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                        core.convert.FromSame] at h
                                                    | Ok q12 =>
                                                      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                                      have er12 := validated_record_success p 12#u8 vr12 hr12
                                                      have et12 := (semantic_success H t12 t13 vr12 q12 hs12).2
                                                      rw [er12] at et12
                                                      change t13 = prefixStep H p t12 12#u8 at et12
                                                      obtain ⟨mut13,_,h⟩ := Relation.bind_ok_inv _ _ _ h
                                                      simp only [uncurry] at h
                                                      obtain ⟨r13,hr13,h⟩ := Relation.bind_ok_inv _ _ _ h
                                                      cases r13 with
                                                      | Err e =>
                                                        simp [core.result.Result.Insts.CoreOpsTry.branch,
                                                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                          core.convert.FromSame] at h
                                                      | Ok vr13 =>
                                                        simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                                        obtain ⟨⟨rr13,t14⟩,hs13,h⟩ := Relation.bind_ok_inv _ _ _ h
                                                        cases rr13 with
                                                        | Err e =>
                                                          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                            core.convert.FromSame] at h
                                                        | Ok q13 =>
                                                          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                                          have er13 := validated_record_success p 13#u8 vr13 hr13
                                                          have et13 := (semantic_success H t13 t14 vr13 q13 hs13).2
                                                          rw [er13] at et13
                                                          change t14 = prefixStep H p t13 13#u8 at et13
                                                          obtain ⟨r14,hr14,h⟩ := Relation.bind_ok_inv _ _ _ h
                                                          cases r14 with
                                                          | Err e =>
                                                            simp [core.result.Result.Insts.CoreOpsTry.branch,
                                                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                              core.convert.FromSame] at h
                                                          | Ok vr14 =>
                                                            simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                                            obtain ⟨⟨rr14,t15⟩,hs14,h⟩ := Relation.bind_ok_inv _ _ _ h
                                                            cases rr14 with
                                                            | Err e =>
                                                              simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                                core.convert.FromSame] at h
                                                            | Ok q14 =>
                                                              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                                              have er14 := validated_record_success p 14#u8 vr14 hr14
                                                              have et14 := (semantic_success H t14 t15 vr14 q14 hs14).2
                                                              rw [er14] at et14
                                                              change t15 = prefixStep H p t14 14#u8 at et14
                                                              have he := Result.ok_injective h
                                                              have hout : t15 = out := (Prod.mk.inj he).2
                                                              rw [← hout]
                                                              simp only [beginRows,List.foldl]
                                                              rw [et14, et13, et12, et11, et10, et9, et8, et7, et6, et5, et4, et3, et2, et1, et0]

#print axioms validated_record_success
#print axioms begin_success
end AspisRefine.SemanticTranscript
end
