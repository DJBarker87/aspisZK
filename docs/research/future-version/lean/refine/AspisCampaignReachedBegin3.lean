import AspisCampaignReachedBegin6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

attribute [local irreducible] reachedState r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

theorem reached_beginTail3 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript3 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (ht : transcript3 = reachedState H «prefix» initial 3)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩) :
    beginTail3Source (dig J) «prefix» transcript3 val val1 val2 =
      beginTail3Source (dig H) «prefix» transcript3 val val1 val2 := by
  subst transcript3
  unfold beginTail3Source
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  apply reached_bind
  intro r hr3
  cases r with
  | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  | Ok vr =>
    have hv := SemanticTranscript.validated_record_success «prefix» 3#u8 vr hr3
    subst vr
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    have hs3 := hs 3 (by omega)
    have e3 : SemanticTranscript.byteRow 3 = 3#u8 := by rfl
    rw [e3] at hs3
    rw [hs3]
    apply reached_bind
    intro pair hc3
    rcases pair with ⟨r,t⟩
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    cases r with
    | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    | Ok q =>
      have ht := (SemanticTranscript.semantic_success H _ t _ q hc3).2
      have hn := reached_next H «prefix» initial 3 (by omega)
      rw [e3] at hn
      rw [hn] at ht
      subst t
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      apply reached_bind
      intro pair hp0
      rcases pair with ⟨unused0,back0⟩
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      apply reached_bind
      intro r hr4
      cases r with
      | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      | Ok vr =>
        have hv := SemanticTranscript.validated_record_success «prefix» 4#u8 vr hr4
        subst vr
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        have hs4 := hs 4 (by omega)
        have e4 : SemanticTranscript.byteRow 4 = 4#u8 := by rfl
        rw [e4] at hs4
        rw [hs4]
        apply reached_bind
        intro pair hc4
        rcases pair with ⟨r,t⟩
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        cases r with
        | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        | Ok q =>
          have ht := (SemanticTranscript.semantic_success H _ t _ q hc4).2
          have hn := reached_next H «prefix» initial 4 (by omega)
          rw [e4] at hn
          rw [hn] at ht
          subst t
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          apply reached_bind
          intro pair hp1
          rcases pair with ⟨unused1,back1⟩
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          apply reached_bind
          intro r hr5
          cases r with
          | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          | Ok vr =>
            have hv := SemanticTranscript.validated_record_success «prefix» 5#u8 vr hr5
            subst vr
            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            have hs5 := hs 5 (by omega)
            have e5 : SemanticTranscript.byteRow 5 = 5#u8 := by rfl
            rw [e5] at hs5
            rw [hs5]
            apply reached_bind
            intro pair hc5
            rcases pair with ⟨r,t⟩
            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            cases r with
            | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            | Ok q =>
              have ht := (SemanticTranscript.semantic_success H _ t _ q hc5).2
              have hn := reached_next H «prefix» initial 5 (by omega)
              rw [e5] at hn
              rw [hn] at ht
              subst t
              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
              apply reached_bind
              intro pair hp2
              rcases pair with ⟨unused2,back2⟩
              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
              apply reached_bind
              intro r hr6
              cases r with
              | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
              | Ok vr =>
                have hv := SemanticTranscript.validated_record_success «prefix» 6#u8 vr hr6
                subst vr
                simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                have hs6 := hs 6 (by omega)
                have e6 : SemanticTranscript.byteRow 6 = 6#u8 := by rfl
                rw [e6] at hs6
                rw [hs6]
                apply reached_bind
                intro pair hc6
                rcases pair with ⟨r,t⟩
                simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                cases r with
                | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                | Ok q =>
                  have ht := (SemanticTranscript.semantic_success H _ t _ q hc6).2
                  have hn := reached_next H «prefix» initial 6 (by omega)
                  rw [e6] at hn
                  rw [hn] at ht
                  subst t
                  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                  apply reached_beginTail6 H J initial
                  · rfl
                  · exact hs

#print axioms reached_beginTail3
end AspisCampaign.SemanticCode
end
