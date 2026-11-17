import AspisCampaignReachedCodeSampler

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

theorem reached_code_begin12 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript13 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val11 : aspis_core.field.QM31)
    (val12 : aspis_core.field.QM31)
    (index_mut_back8 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize)
    (ht : transcript13 = reachedState H «prefix» initial 13)
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩).program) :
    eval J (beginTail12 «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8).program =
      eval H (beginTail12 «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8).program := by
  subst transcript13
  unfold beginTail12
  try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
  apply reached_eval_pure H J
  intro pair hp0
  rcases pair with ⟨unused0,back0⟩
  try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
  apply reached_eval_pure H J
  intro r hr13
  cases r with
  | Err e => reached_pure_tail H J
  | Ok vr =>
    have hv := SemanticTranscript.validated_record_success «prefix» 13#u8 vr hr13
    subst vr
    simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
    have hs13 := hs 13 (by omega)
    have e13 : SemanticTranscript.byteRow 13 = 13#u8 := by rfl
    rw [e13] at hs13
    apply reached_eval_bind H J
    · exact hs13
    · intro pair hc13
      rw [semanticValidated_source] at hc13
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
        have ht := (SemanticTranscript.semantic_success H _ t _ q hc13).2
        have hn := reached_next H «prefix» initial 13 (by omega)
        rw [e13] at hn
        rw [hn] at ht
        subst t
        try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
        apply reached_eval_pure H J
        intro r hr14
        cases r with
        | Err e => reached_pure_tail H J
        | Ok vr =>
          have hv := SemanticTranscript.validated_record_success «prefix» 14#u8 vr hr14
          subst vr
          simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
          have hs14 := hs 14 (by omega)
          have e14 : SemanticTranscript.byteRow 14 = 14#u8 := by rfl
          rw [e14] at hs14
          apply reached_eval_bind H J
          · exact hs14
          · intro pair hc14
            rw [semanticValidated_source] at hc14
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
              have ht := (SemanticTranscript.semantic_success H _ t _ q hc14).2
              have hn := reached_next H «prefix» initial 14 (by omega)
              rw [e14] at hn
              rw [hn] at ht
              subst t
              try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
              rfl

#print axioms reached_code_begin12
end AspisCampaign.SemanticCode
end
