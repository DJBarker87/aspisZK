import AspisCampaignReachedBegin3

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

attribute [local irreducible] reachedState r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

theorem reached_beginHead (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript : SemanticTranscript.T)
    (ht : transcript = reachedState H «prefix» initial 0)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩) :
    beginHeadSource (dig J) «prefix» transcript  =
      beginHeadSource (dig H) «prefix» transcript  := by
  subst transcript
  unfold beginHeadSource
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  apply reached_bind
  intro r hr0
  cases r with
  | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  | Ok vr =>
    have hv := SemanticTranscript.validated_record_success «prefix» 0#u8 vr hr0
    subst vr
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    have hs0 := hs 0 (by omega)
    have e0 : SemanticTranscript.byteRow 0 = 0#u8 := by rfl
    rw [e0] at hs0
    rw [hs0]
    apply reached_bind
    intro pair hc0
    rcases pair with ⟨r,t⟩
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    cases r with
    | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    | Ok q =>
      have ht := (SemanticTranscript.semantic_success H _ t _ q hc0).2
      have hn := reached_next H «prefix» initial 0 (by omega)
      rw [e0] at hn
      rw [hn] at ht
      subst t
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      apply reached_bind
      intro r hr1
      cases r with
      | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      | Ok vr =>
        have hv := SemanticTranscript.validated_record_success «prefix» 1#u8 vr hr1
        subst vr
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        have hs1 := hs 1 (by omega)
        have e1 : SemanticTranscript.byteRow 1 = 1#u8 := by rfl
        rw [e1] at hs1
        rw [hs1]
        apply reached_bind
        intro pair hc1
        rcases pair with ⟨r,t⟩
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        cases r with
        | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        | Ok q =>
          have ht := (SemanticTranscript.semantic_success H _ t _ q hc1).2
          have hn := reached_next H «prefix» initial 1 (by omega)
          rw [e1] at hn
          rw [hn] at ht
          subst t
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          apply reached_bind
          intro r hr2
          cases r with
          | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          | Ok vr =>
            have hv := SemanticTranscript.validated_record_success «prefix» 2#u8 vr hr2
            subst vr
            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            have hs2 := hs 2 (by omega)
            have e2 : SemanticTranscript.byteRow 2 = 2#u8 := by rfl
            rw [e2] at hs2
            rw [hs2]
            apply reached_bind
            intro pair hc2
            rcases pair with ⟨r,t⟩
            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            cases r with
            | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            | Ok q =>
              have ht := (SemanticTranscript.semantic_success H _ t _ q hc2).2
              have hn := reached_next H «prefix» initial 2 (by omega)
              rw [e2] at hn
              rw [hn] at ht
              subst t
              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
              apply reached_beginTail3 H J initial
              · rfl
              · exact hs

#print axioms reached_beginHead
end AspisCampaign.SemanticCode
end
