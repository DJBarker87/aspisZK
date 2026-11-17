import AspisCampaignReachedSampler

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

theorem code_pure_ok {α : Type} (a : α) : DigCode.ofResult (.ok a) = .done a := rfl

theorem code_bind_done {α β : Type} (a : α) (k : α → DigCode β) :
    (DigCode.done a).bind k = k a := rfl

/-- Replay composes through a successful returned value, retaining the full
ordered read list. Abort/divergence ends the bind without a continuation. -/
theorem reached_eval_bind {α β : Type} (H J : Oracle) (p : DigCode α)
    (k : α → DigCode β)
    (hp : eval J p.program = eval H p.program)
    (hk : ∀ a, p.run (dig H) = .ok a →
      eval J (k a).program = eval H (k a).program) :
    eval J (p.bind k).program = eval H (p.bind k).program := by
  induction p with
  | done a => exact hk a rfl
  | fail e => rfl
  | div => rfl
  | call ps next ih =>
    have ha : J (flatten ps) = H (flatten ps) := by
      have he := congrArg (fun x => x.1.head?) hp
      simpa only [DigCode.program,eval,List.head?_cons,Option.some.injEq,Prod.mk.injEq,true_and] using he
    simp only [DigCode.program,eval,ha] at hp
    have ht : eval J (next (bytesOf (H (flatten ps)))).program =
        eval H (next (bytesOf (H (flatten ps)))).program := by
      apply Prod.ext
      · exact (List.cons.inj (congrArg Prod.fst hp)).2
      · have hv := congrArg Prod.snd hp
        exact hv
    have hc := ih (bytesOf (H (flatten ps))) ht (by
      intro a h
      apply hk a
      simpa only [DigCode.run,dig,bind_tc_eq,bind_ok] using h)
    simpa only [DigCode.bind,DigCode.program,eval,ha] using
      congrArg (fun x => ((flatten ps,H (flatten ps))::x.1,x.2)) hc

/-- No read is introduced by a literal emitted pure operation, including its
outer abort/divergence cases. -/
theorem reached_eval_pure {α β : Type} (H J : Oracle) (m : Result α)
    (k : α → DigCode β)
    (hk : ∀ a, m = .ok a → eval J (k a).program = eval H (k a).program) :
    eval J ((DigCode.ofResult m).bind k).program =
      eval H ((DigCode.ofResult m).bind k).program := by
  cases m using Result.cases with
  | ret a => exact hk a rfl
  | div => rfl
  | vis i k => cases i; rfl

#print axioms reached_eval_bind
#print axioms reached_eval_pure
end AspisCampaign.SemanticCode
end
