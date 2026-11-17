import AspisCampaignReachedSchedule

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

attribute [local irreducible] reachedState r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

theorem reached_finish (H J : Oracle) (initial : State) (pub : SourcePublic)
    (p : r1_wire.Prefix) (ch : aspis_core.state_only_prefix.r0.Challenges)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩)
    (hc : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.circle_validated (dig J) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.circle_validated (dig H) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩) :
    r1_semantic.verify_finish_unobserved (dig J) pub p (reachedState H p initial 15) ch =
      r1_semantic.verify_finish_unobserved (dig H) pub p (reachedState H p initial 15) ch := by
  unfold r1_semantic.verify_finish_unobserved
  rw [reached_rounds H J initial p _ rfl hs]
  apply reached_bind
  intro r hrounds
  cases r with
  | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  | Ok triple =>
    rcases triple with ⟨running,alpha,t⟩
    have ht := reached_rounds_next H initial p t running alpha hrounds
    subst t
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    apply reached_bind
    intro r h_r
    cases r with
    | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    | Ok claims =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      apply reached_bind
      intro termresult h_termresult
      apply reached_bind
      intro r h_r
      cases r with
      | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      | Ok terminal =>
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        apply reached_bind
        intro a h_a
        apply reached_bind
        intro a1 h_a1
        apply reached_bind
        intro a2 h_a2
        apply reached_bind
        intro q0 h_q0
        apply reached_bind
        intro mask h_mask
        apply reached_bind
        intro r h_r
        cases r with
        | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        | Ok vr =>
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          have hv := SemanticTranscript.validated_record_success p 25#u8 vr h_r
          subst vr
          apply reached_bind
          intro r h_r
          cases r with
          | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
          | Ok extra =>
            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
            apply reached_bind
            intro q1 h_q1
            apply reached_bind
            intro q2 h_q2
            apply reached_bind
            intro q3 h_q3
            apply reached_bind
            intro masked h_masked
            apply reached_bind
            intro b h_b
            split
            · rfl
            ·
              apply reached_bind
              intro before h_before
              try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
              have hh := hc 25 (by omega)
              have er : SemanticTranscript.byteRow 25 = 25#u8 := by rfl
              rw [er] at hh
              rw [hh]
              apply reached_bind
              intro pair h_pair
              rcases pair with ⟨r,t⟩
              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
              cases r with
              | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
              | Ok q =>
                have ht := (SemanticTranscript.circle_success H _ t _ q h_pair).2
                have hn := reached_next H p initial 25 (by omega)
                rw [er] at hn
                rw [hn] at ht
                subst t
                simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                apply reached_bind
                intro r h_r
                cases r with
                | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                | Ok vr =>
                  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                  have hv := SemanticTranscript.validated_record_success p 26#u8 vr h_r
                  subst vr
                  apply reached_bind
                  intro r h_r
                  cases r with
                  | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                  | Ok before_z1 =>
                    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                    try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
                    have hh := hc 26 (by omega)
                    have er : SemanticTranscript.byteRow 26 = 26#u8 := by rfl
                    rw [er] at hh
                    rw [hh]

#print axioms reached_finish
end AspisCampaign.SemanticCode
end
