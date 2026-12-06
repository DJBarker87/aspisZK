import AspisPrivacyCertificate63_69er
import AspisPrivacyCertificate63_64w2

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Exact prelude record erasure, isolated from the suffix continuation.
No branch, answer, Good or comparison premise. -/
theorem labelled_prelude_record69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) :
    (eval (nativeLabelHash36s H) (record33 (labelledPrelude36s s k st))).2 =
      eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput) := by
  rw [eval_record33_36s]
  exact (erase_eval36s H (labelledPrelude36s s k st)).symm.trans
    (congrArg (eval H) (erase_prelude33 _ _ _ _ _ _ _))

#print axioms labelled_prelude_record69
end PTOP.AspisPrivacyCertificate62
