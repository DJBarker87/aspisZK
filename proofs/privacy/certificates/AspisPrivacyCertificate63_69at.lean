import AspisPrivacyCertificate63_69ai

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Converse of receipt reachability for the literal retry loop, on EVERY
exit. The ADDED reachability fact supplies the actual threaded store. -/
theorem reached_receipt69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (store : Store) (k : Nat) (target : Store)
    (reached_added : Reached35 H s fuel start store k target) :
    ∃ r ∈ (callAnswers21 H s fuel start store).2.attempts,
      r.index = k ∧ r.result = (eval H (attemptCode21 s k target)).2 := by
  induction reached_added with
  | here n k store =>
    refine ⟨⟨k,(eval H (attemptCode21 s k store)).1,(eval H (attemptCode21 s k store)).2⟩,?_,rfl,rfl⟩
    cases outcome_added : (eval H (attemptCode21 s k store)).2.outcome <;>
      simp [callAnswers21,attemptAnswers21,outcome_added,prependAttempt21,terminalCall21]
  | next n start store why k target refused_added tail_added ih =>
    obtain ⟨r,member_added,index_added,result_added⟩ := ih
    refine ⟨r,?_,index_added,result_added⟩
    simp only [callAnswers21,attemptAnswers21,refused_added,prependAttempt21]
    exact List.mem_cons_of_mem _ member_added

#print axioms reached_receipt69
end PTOP.AspisPrivacyCertificate62
