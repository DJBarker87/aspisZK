import AspisCampaignReachedBegin9

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

attribute [local irreducible] reachedState r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

theorem reached_beginTail6 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript7 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val5 : aspis_core.field.QM31)
    (val6 : aspis_core.field.QM31)
    (index_mut_back2 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize)
    (ht : transcript7 = reachedState H «prefix» initial 7)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩) :
    beginTail6Source (dig J) «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2 =
      beginTail6Source (dig H) «prefix» transcript7 val val1 val2 val5 val6 index_mut_back2 := by
  subst transcript7
  unfold beginTail6Source
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  apply reached_bind
  intro pair hp0
  rcases pair with ⟨unused0,back0⟩
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  apply reached_bind
  intro r hr7
  cases r with
  | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  | Ok vr =>
    have hv := SemanticTranscript.validated_record_success «prefix» 7#u8 vr hr7
    subst vr
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    have hs7 := hs 7 (by omega)
    have e7 : SemanticTranscript.byteRow 7 = 7#u8 := by rfl
    rw [e7] at hs7
    rw [hs7]
    apply reached_bind
    intro pair hc7
    rcases pair with ⟨r,t⟩
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    cases r with
    | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    | Ok q =>
      have ht := (SemanticTranscript.semantic_success H _ t _ q hc7).2
      have hn := reached_next H «prefix» initial 7 (by omega)
      rw [e7] at hn
      rw [hn] at ht
      subst t
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      apply reached_bind
      intro pair hp1
      rcases pair with ⟨unused1,back1⟩
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      apply reached_bind
      intro r hr8
      cases r with
      | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      | Ok vr =>
        have hv := SemanticTranscript.validated_record_success «prefix» 8#u8 vr hr8
        subst vr
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        have hs8 := hs 8 (by omega)
        have e8 : SemanticTranscript.byteRow 8 = 8#u8 := by rfl
        rw [e8] at hs8
        rw [hs8]
        apply reached_bind
        intro pair hc8
        rcases pair with ⟨r,t⟩
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        cases r with
        | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        | Ok q =>
          have ht := (SemanticTranscript.semantic_success H _ t _ q hc8).2
          have hn := reached_next H «prefix» initial 8 (by omega)
          rw [e8] at hn
          rw [hn] at ht
          subst t
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          apply reached_bind
          intro pair hp2
          rcases pair with ⟨unused2,back2⟩
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          apply reached_bind
          intro r hr9
          cases r with
          | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          | Ok vr =>
            have hv := SemanticTranscript.validated_record_success «prefix» 9#u8 vr hr9
            subst vr
            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            have hs9 := hs 9 (by omega)
            have e9 : SemanticTranscript.byteRow 9 = 9#u8 := by rfl
            rw [e9] at hs9
            rw [hs9]
            apply reached_bind
            intro pair hc9
            rcases pair with ⟨r,t⟩
            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            cases r with
            | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            | Ok q =>
              have ht := (SemanticTranscript.semantic_success H _ t _ q hc9).2
              have hn := reached_next H «prefix» initial 9 (by omega)
              rw [e9] at hn
              rw [hn] at ht
              subst t
              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
              apply reached_beginTail9 H J initial
              · rfl
              · exact hs

#print axioms reached_beginTail6
end AspisCampaign.SemanticCode
end
