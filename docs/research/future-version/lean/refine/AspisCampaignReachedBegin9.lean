import AspisCampaignReachedBegin12

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

attribute [local irreducible] reachedState r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

theorem reached_beginTail9 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript10 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val8 : aspis_core.field.QM31)
    (val9 : aspis_core.field.QM31)
    (index_mut_back5 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize)
    (ht : transcript10 = reachedState H «prefix» initial 10)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩) :
    beginTail9Source (dig J) «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5 =
      beginTail9Source (dig H) «prefix» transcript10 val val1 val2 val8 val9 index_mut_back5 := by
  subst transcript10
  unfold beginTail9Source
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  apply reached_bind
  intro pair hp0
  rcases pair with ⟨unused0,back0⟩
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  apply reached_bind
  intro r hr10
  cases r with
  | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  | Ok vr =>
    have hv := SemanticTranscript.validated_record_success «prefix» 10#u8 vr hr10
    subst vr
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    have hs10 := hs 10 (by omega)
    have e10 : SemanticTranscript.byteRow 10 = 10#u8 := by rfl
    rw [e10] at hs10
    rw [hs10]
    apply reached_bind
    intro pair hc10
    rcases pair with ⟨r,t⟩
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    cases r with
    | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    | Ok q =>
      have ht := (SemanticTranscript.semantic_success H _ t _ q hc10).2
      have hn := reached_next H «prefix» initial 10 (by omega)
      rw [e10] at hn
      rw [hn] at ht
      subst t
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      apply reached_bind
      intro pair hp1
      rcases pair with ⟨unused1,back1⟩
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      apply reached_bind
      intro r hr11
      cases r with
      | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      | Ok vr =>
        have hv := SemanticTranscript.validated_record_success «prefix» 11#u8 vr hr11
        subst vr
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        have hs11 := hs 11 (by omega)
        have e11 : SemanticTranscript.byteRow 11 = 11#u8 := by rfl
        rw [e11] at hs11
        rw [hs11]
        apply reached_bind
        intro pair hc11
        rcases pair with ⟨r,t⟩
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        cases r with
        | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        | Ok q =>
          have ht := (SemanticTranscript.semantic_success H _ t _ q hc11).2
          have hn := reached_next H «prefix» initial 11 (by omega)
          rw [e11] at hn
          rw [hn] at ht
          subst t
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          apply reached_bind
          intro pair hp2
          rcases pair with ⟨unused2,back2⟩
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          apply reached_bind
          intro r hr12
          cases r with
          | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          | Ok vr =>
            have hv := SemanticTranscript.validated_record_success «prefix» 12#u8 vr hr12
            subst vr
            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            have hs12 := hs 12 (by omega)
            have e12 : SemanticTranscript.byteRow 12 = 12#u8 := by rfl
            rw [e12] at hs12
            rw [hs12]
            apply reached_bind
            intro pair hc12
            rcases pair with ⟨r,t⟩
            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            cases r with
            | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            | Ok q =>
              have ht := (SemanticTranscript.semantic_success H _ t _ q hc12).2
              have hn := reached_next H «prefix» initial 12 (by omega)
              rw [e12] at hn
              rw [hn] at ht
              subst t
              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
              apply reached_beginTail12 H J initial
              · rfl
              · exact hs

#print axioms reached_beginTail9
end AspisCampaign.SemanticCode
end
