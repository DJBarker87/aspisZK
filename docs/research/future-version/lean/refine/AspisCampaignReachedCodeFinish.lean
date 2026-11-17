import AspisCampaignReachedCodeRounds

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local irreducible] reachedState r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

theorem reached_code_finish (H J : Oracle) (initial : State) (pub : SourcePublic)
    (p : r1_wire.Prefix) (ch : aspis_core.state_only_prefix.r0.Challenges)
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program)
    (hc : ∀ n, n ≤ 26 →
      eval J (circleValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program =
      eval H (circleValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program) :
    eval J (semanticFinish pub p (reachedState H p initial 15) ch).program =
      eval H (semanticFinish pub p (reachedState H p initial 15) ch).program := by
  unfold semanticFinish
  try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
  apply reached_eval_bind H J
  · exact reached_code_rounds H J initial p _ rfl hs
  · intro r hrounds
    rw [semanticRounds_source] at hrounds
    apply reached_eval_pure H J
    intro cf hcf
    cases r with
    | Err e =>
      have he := Result.ok_injective hcf
      subst cf
      reached_pure_tail H J
    | Ok triple =>
      have he := Result.ok_injective hcf
      subst cf
      rcases triple with ⟨running,alpha,t⟩
      have ht := reached_rounds_next H initial p t running alpha hrounds
      subst t
      try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
      apply reached_eval_pure H J
      intro r h_r
      cases r with
      | Err e => reached_pure_tail H J
      | Ok claims =>
        try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
        apply reached_eval_pure H J
        intro termresult h_termresult
        apply reached_eval_pure H J
        intro r h_r
        cases r with
        | Err e => reached_pure_tail H J
        | Ok terminal =>
          try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
          apply reached_eval_pure H J
          intro a h_a
          apply reached_eval_pure H J
          intro a1 h_a1
          apply reached_eval_pure H J
          intro a2 h_a2
          apply reached_eval_pure H J
          intro q0 h_q0
          apply reached_eval_pure H J
          intro mask h_mask
          apply reached_eval_pure H J
          intro r h_r
          cases r with
          | Err e => reached_pure_tail H J
          | Ok vr =>
            try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
            have hv := SemanticTranscript.validated_record_success p 25#u8 vr h_r
            subst vr
            apply reached_eval_pure H J
            intro r h_r
            cases r with
            | Err e => reached_pure_tail H J
            | Ok extra =>
              try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
              apply reached_eval_pure H J
              intro q1 h_q1
              apply reached_eval_pure H J
              intro q2 h_q2
              apply reached_eval_pure H J
              intro q3 h_q3
              apply reached_eval_pure H J
              intro masked h_masked
              apply reached_eval_pure H J
              intro b h_b
              split
              · rfl
              ·
                apply reached_eval_pure H J
                intro before h_before
                try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                have hh := hc 25 (by omega)
                have er : SemanticTranscript.byteRow 25 = 25#u8 := by rfl
                rw [er] at hh
                apply reached_eval_bind H J
                · exact hh
                · intro pair h_pair
                  rw [circleValidated_source] at h_pair
                  rcases pair with ⟨r,t⟩
                  try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                  apply reached_eval_pure H J
                  intro cf h_cf
                  cases r with
                  | Err e =>
                    have he := Result.ok_injective h_cf
                    subst cf
                    reached_pure_tail H J
                  | Ok q =>
                    have he := Result.ok_injective h_cf
                    subst cf
                    have ht := (SemanticTranscript.circle_success H _ t _ q h_pair).2
                    have hn := reached_next H p initial 25 (by omega)
                    rw [er] at hn
                    rw [hn] at ht
                    subst t
                    try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                    apply reached_eval_pure H J
                    intro r h_r
                    cases r with
                    | Err e => reached_pure_tail H J
                    | Ok vr =>
                      try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                      have hv := SemanticTranscript.validated_record_success p 26#u8 vr h_r
                      subst vr
                      apply reached_eval_pure H J
                      intro r h_r
                      cases r with
                      | Err e => reached_pure_tail H J
                      | Ok before_z1 =>
                        try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                        try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                        have hh := hc 26 (by omega)
                        have er : SemanticTranscript.byteRow 26 = 26#u8 := by rfl
                        rw [er] at hh
                        apply reached_eval_bind H J
                        · exact hh
                        · intro pair h_pair
                          reached_pure_tail H J

#print axioms reached_code_finish
end AspisCampaign.SemanticCode
end
