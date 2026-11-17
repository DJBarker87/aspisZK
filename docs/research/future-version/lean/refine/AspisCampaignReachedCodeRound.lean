import AspisCampaignReachedCodeBeginHead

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

theorem reached_code_round (H J : Oracle) (initial : State) (p : r1_wire.Prefix)
    (t : SemanticTranscript.T) (alpha : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : Usize) (hr : round.val < 10)
    (ht : t = reachedState H p initial (15+round.val))
    (hs : ∀ n, n ≤ 26 →
      eval J (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program =
      eval H (semanticValidated (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩).program) :
    eval J (semanticRound p t alpha running round).program =
      eval H (semanticRound p t alpha running round).program := by
  subst t
  have er : U8.wrapping_add 15#u8 (UScalar.cast .U8 round) =
      SemanticTranscript.byteRow (15+round.val) := by
    apply UScalar.val_eq_imp
    rw [SemanticTranscript.semantic_round_row round hr,
      SemanticTranscript.byteRow_val _ (by omega)]
  unfold semanticRound
  simp only [Bind.bind,lift,code_pure_ok,code_bind_done,er]
  apply reached_eval_pure H J
  intro r hrec
  cases r with
  | Err e =>
    simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
    reached_pure_tail H J
  | Ok vr =>
    have hv := SemanticTranscript.validated_record_success p _ vr hrec
    subst vr
    simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
    apply reached_eval_pure H J
    intro r hd
    cases r with
    | Err e =>
      simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
      reached_pure_tail H J
    | Ok vals =>
      simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
      apply reached_eval_pure H J
      intro boundary hb
      apply reached_eval_pure H J
      intro b he
      split
      · rfl
      · try simp only [Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,code_pure_ok,code_bind_done]
        apply reached_eval_bind H J
        · exact hs (15+round.val) (by omega)
        · intro pair hp
          rcases pair with ⟨r,t⟩
          apply reached_eval_pure H J
          intro cf hc
          cases r with
          | Err e =>
            have he := Result.ok_injective hc
            subst cf
            reached_pure_tail H J
          | Ok q =>
            have he := Result.ok_injective hc
            subst cf
            apply reached_eval_pure H J
            intro alpha ha
            apply reached_eval_pure H J
            intro value hv
            rfl

#print axioms reached_code_round
end AspisCampaign.SemanticCode
end
