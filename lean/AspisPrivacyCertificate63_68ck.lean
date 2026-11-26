import AspisPrivacyCertificate63_68cf

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] attempt33 labelledPrelude36s

/-- Pure list prefix join; the witness is explicit. -/
theorem append_prefix_tail68 {A : Type} (left middle right : List A) :
    ∃ tail, (left ++ middle) ++ right = left ++ tail :=
  ⟨middle ++ right,List.append_assoc left middle right⟩

/-- The first prelude is a literal labelled prefix of the actual guarded
call on every prechecked input, including refusal/retry continuations. -/
theorem labelled_prelude_prefix68 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) :
    ∃ tail, (eval (nativeLabelHash36s H) (guarded33 s store)).1 =
      (eval (nativeLabelHash36s H) (labelledPrelude36s s 0 store)).1 ++ tail := by
  unfold guarded33
  rw [if_pos precheck_added,call33,eval_bind,eval_record33_36s]
  rw [labelled_attempt_reads36s]
  dsimp only
  exact append_prefix_tail68 _ _ _

#print axioms append_prefix_tail68
#print axioms labelled_prelude_prefix68
end PTOP.AspisPrivacyCertificate62
