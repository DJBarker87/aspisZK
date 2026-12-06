import AspisPrivacyCertificate63_69dc
import AspisPrivacyCertificate63_69ds

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33

/-- Every reached attempt is a literal chronological segment, including
retry predecessors and their threaded stores. ADDED reachability is the
original native relation, with no answer, length or label comparison. -/
theorem reached_labelled_segment69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (store : Store) (k : Nat) (target : Store)
    (reached_added : Reached35 H s fuel start store k target) :
    ∃ before after, (eval (nativeLabelHash36s H) (call33 s fuel start store)).1 =
      before ++ (eval (nativeLabelHash36s H) (attempt33 s k target)).1 ++ after := by
  induction reached_added with
  | here n k store =>
    simp only [call33,eval_bind,eval_record33_36s]
    exact ⟨[],_,rfl⟩
  | next n k store why j target refused_added tail_added ih =>
    have same_added : (eval (nativeLabelHash36s H) (attempt33 s k store)).2 =
        (eval H (attemptCode21 s k store)).2 :=
      (congrArg Prod.snd (labelled_attempt_native36s H s k store)).symm
    have outcome_added : (eval (nativeLabelHash36s H) (attempt33 s k store)).2.outcome = .refused why := by
      rw [same_added]; exact refused_added
    simp only [call33,eval_bind,eval_record33_36s,outcome_added,eval,List.append_nil]
    rw [congrArg AttemptResult21.store same_added]
    obtain ⟨before,after,segment_added⟩ := ih
    refine ⟨(eval (nativeLabelHash36s H) (attempt33 s k store)).1 ++ before,after,?_⟩
    rw [segment_added]
    exact segment_prepend69 _ _ _ _

#print axioms reached_labelled_segment69
end PTOP.AspisPrivacyCertificate62
