import AspisCampaignReachedCodeRound
import AspisCampaignReachedSchedule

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

theorem reached_code_rounds (H J : Oracle) (initial : State) (p : r1_wire.Prefix)
    (t : SemanticTranscript.T) (ht : t = reachedState H p initial 15)
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program) :
    eval J (semanticRounds p t).program = eval H (semanticRounds p t).program := by
  subst t
  unfold semanticRounds
  try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
  apply reached_eval_pure H J
  intro r hr
  cases r with
  | Err e => reached_pure_tail H J
  | Ok vr =>
    simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
    apply reached_eval_pure H J
    intro r hd
    cases r with
    | Err e => reached_pure_tail H J
    | Ok vals =>
      simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
      apply reached_eval_pure H J
      intro running hrun
      apply reached_eval_bind H J (semanticRound p (reachedState H p initial 15) (Array.repeat 10#usize aspis_core.field.QM31.ZERO) running 0#usize)
      · exact reached_code_round H J initial p _ _ _ 0#usize (by scalar_tac) rfl hs
      · intro r hround0
        rw [semanticRound_source] at hround0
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
          have ht := reached_round_next H initial p _ _ alpha _ running 0#usize (by scalar_tac) rfl t hround0
          change t = reachedState H p initial 16 at ht
          subst t
          try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
          apply reached_eval_bind H J (semanticRound p (reachedState H p initial 16) alpha running 1#usize)
          · exact reached_code_round H J initial p _ _ _ 1#usize (by scalar_tac) rfl hs
          · intro r hround1
            rw [semanticRound_source] at hround1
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
              have ht := reached_round_next H initial p _ _ alpha _ running 1#usize (by scalar_tac) rfl t hround1
              change t = reachedState H p initial 17 at ht
              subst t
              try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
              apply reached_eval_bind H J (semanticRound p (reachedState H p initial 17) alpha running 2#usize)
              · exact reached_code_round H J initial p _ _ _ 2#usize (by scalar_tac) rfl hs
              · intro r hround2
                rw [semanticRound_source] at hround2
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
                  have ht := reached_round_next H initial p _ _ alpha _ running 2#usize (by scalar_tac) rfl t hround2
                  change t = reachedState H p initial 18 at ht
                  subst t
                  try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                  apply reached_eval_bind H J (semanticRound p (reachedState H p initial 18) alpha running 3#usize)
                  · exact reached_code_round H J initial p _ _ _ 3#usize (by scalar_tac) rfl hs
                  · intro r hround3
                    rw [semanticRound_source] at hround3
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
                      have ht := reached_round_next H initial p _ _ alpha _ running 3#usize (by scalar_tac) rfl t hround3
                      change t = reachedState H p initial 19 at ht
                      subst t
                      try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                      apply reached_eval_bind H J (semanticRound p (reachedState H p initial 19) alpha running 4#usize)
                      · exact reached_code_round H J initial p _ _ _ 4#usize (by scalar_tac) rfl hs
                      · intro r hround4
                        rw [semanticRound_source] at hround4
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
                          have ht := reached_round_next H initial p _ _ alpha _ running 4#usize (by scalar_tac) rfl t hround4
                          change t = reachedState H p initial 20 at ht
                          subst t
                          try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                          apply reached_eval_bind H J (semanticRound p (reachedState H p initial 20) alpha running 5#usize)
                          · exact reached_code_round H J initial p _ _ _ 5#usize (by scalar_tac) rfl hs
                          · intro r hround5
                            rw [semanticRound_source] at hround5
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
                              have ht := reached_round_next H initial p _ _ alpha _ running 5#usize (by scalar_tac) rfl t hround5
                              change t = reachedState H p initial 21 at ht
                              subst t
                              try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                              apply reached_eval_bind H J (semanticRound p (reachedState H p initial 21) alpha running 6#usize)
                              · exact reached_code_round H J initial p _ _ _ 6#usize (by scalar_tac) rfl hs
                              · intro r hround6
                                rw [semanticRound_source] at hround6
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
                                  have ht := reached_round_next H initial p _ _ alpha _ running 6#usize (by scalar_tac) rfl t hround6
                                  change t = reachedState H p initial 22 at ht
                                  subst t
                                  try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                                  apply reached_eval_bind H J (semanticRound p (reachedState H p initial 22) alpha running 7#usize)
                                  · exact reached_code_round H J initial p _ _ _ 7#usize (by scalar_tac) rfl hs
                                  · intro r hround7
                                    rw [semanticRound_source] at hround7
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
                                      have ht := reached_round_next H initial p _ _ alpha _ running 7#usize (by scalar_tac) rfl t hround7
                                      change t = reachedState H p initial 23 at ht
                                      subst t
                                      try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                                      apply reached_eval_bind H J (semanticRound p (reachedState H p initial 23) alpha running 8#usize)
                                      · exact reached_code_round H J initial p _ _ _ 8#usize (by scalar_tac) rfl hs
                                      · intro r hround8
                                        rw [semanticRound_source] at hround8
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
                                          have ht := reached_round_next H initial p _ _ alpha _ running 8#usize (by scalar_tac) rfl t hround8
                                          change t = reachedState H p initial 24 at ht
                                          subst t
                                          try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
                                          apply reached_eval_bind H J (semanticRound p (reachedState H p initial 24) alpha running 9#usize)
                                          · exact reached_code_round H J initial p _ _ _ 9#usize (by scalar_tac) rfl hs
                                          · intro r hround9
                                            rw [semanticRound_source] at hround9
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
                                              rfl

#print axioms reached_code_rounds
end AspisCampaign.SemanticCode
end
