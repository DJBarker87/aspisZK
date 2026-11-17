import AspisCampaignReachedCodeBegin3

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

theorem reached_code_beginHead (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript : SemanticTranscript.T)
    (ht : transcript = reachedState H «prefix» initial 0)
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program) :
    eval J (beginSemantic «prefix» transcript ).program =
      eval H (beginSemantic «prefix» transcript ).program := by
  subst transcript
  unfold beginSemantic
  try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
  apply reached_eval_pure H J
  intro r hr0
  cases r with
  | Err e => reached_pure_tail H J
  | Ok vr =>
    have hv := SemanticTranscript.validated_record_success «prefix» 0#u8 vr hr0
    subst vr
    simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
    have hs0 := hs 0 (by omega)
    have e0 : SemanticTranscript.byteRow 0 = 0#u8 := by rfl
    rw [e0] at hs0
    apply reached_eval_bind H J
    · exact hs0
    · intro pair hc0
      rw [semanticValidated_source] at hc0
      rcases pair with ⟨r,t⟩
      try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
      apply reached_eval_pure H J
      intro cf hcf
      cases r with
      | Err e =>
        have he := Result.ok_injective hcf
        subst cf
        reached_pure_tail H J
      | Ok q =>
        have he := Result.ok_injective hcf
        subst cf
        have ht := (SemanticTranscript.semantic_success H _ t _ q hc0).2
        have hn := reached_next H «prefix» initial 0 (by omega)
        rw [e0] at hn
        rw [hn] at ht
        subst t
        try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
        apply reached_eval_pure H J
        intro r hr1
        cases r with
        | Err e => reached_pure_tail H J
        | Ok vr =>
          have hv := SemanticTranscript.validated_record_success «prefix» 1#u8 vr hr1
          subst vr
          simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
          have hs1 := hs 1 (by omega)
          have e1 : SemanticTranscript.byteRow 1 = 1#u8 := by rfl
          rw [e1] at hs1
          apply reached_eval_bind H J
          · exact hs1
          · intro pair hc1
            rw [semanticValidated_source] at hc1
            rcases pair with ⟨r,t⟩
            try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
            apply reached_eval_pure H J
            intro cf hcf
            cases r with
            | Err e =>
              have he := Result.ok_injective hcf
              subst cf
              reached_pure_tail H J
            | Ok q =>
              have he := Result.ok_injective hcf
              subst cf
              have ht := (SemanticTranscript.semantic_success H _ t _ q hc1).2
              have hn := reached_next H «prefix» initial 1 (by omega)
              rw [e1] at hn
              rw [hn] at ht
              subst t
              try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
              apply reached_eval_pure H J
              intro r hr2
              cases r with
              | Err e => reached_pure_tail H J
              | Ok vr =>
                have hv := SemanticTranscript.validated_record_success «prefix» 2#u8 vr hr2
                subst vr
                simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                have hs2 := hs 2 (by omega)
                have e2 : SemanticTranscript.byteRow 2 = 2#u8 := by rfl
                rw [e2] at hs2
                apply reached_eval_bind H J
                · exact hs2
                · intro pair hc2
                  rw [semanticValidated_source] at hc2
                  rcases pair with ⟨r,t⟩
                  try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                  apply reached_eval_pure H J
                  intro cf hcf
                  cases r with
                  | Err e =>
                    have he := Result.ok_injective hcf
                    subst cf
                    reached_pure_tail H J
                  | Ok q =>
                    have he := Result.ok_injective hcf
                    subst cf
                    have ht := (SemanticTranscript.semantic_success H _ t _ q hc2).2
                    have hn := reached_next H «prefix» initial 2 (by omega)
                    rw [e2] at hn
                    rw [hn] at ht
                    subst t
                    try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                    apply reached_code_begin3 H J initial
                    · rfl
                    · exact hs

#print axioms reached_code_beginHead
end AspisCampaign.SemanticCode
end
