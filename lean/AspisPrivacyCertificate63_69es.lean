import AspisPrivacyCertificate63_69et
import AspisPrivacyCertificate63_64w2

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Every actually rejected prelude has an EMPTY labelled suffix. The
ADDED branch is the original prelude result, including either sampler cut. -/
theorem labelled_after_rejected69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (why : Rejection)
    (rejected_added : (eval H (preludeProgram14m
      (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Rejected why) :
    (eval (nativeLabelHash36s H) (labelledAfter36s H s k st)).1 = [] := by
  unfold labelledAfter36s
  rw [labelled_prelude_record69]
  obtain ⟨o,after_added⟩ := afterPrelude_rejected64 H k _ s.publicInput s.history s.helper
    (selectPadding14m s.fallbackPadding (padding21 s)
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2)
    (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4
    (backbone21 s).arith5 why rejected_added
  rw [after_added]
  rfl

/-- An actually rejected attempt adds no labels after the prelude. -/
theorem labelled_attempt_rejected69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (why : Rejection)
    (rejected_added : (eval H (preludeProgram14m
      (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Rejected why) :
    (eval (nativeLabelHash36s H) (attempt33 s k st)).1 =
      (eval (nativeLabelHash36s H) (labelledPrelude36s s k st)).1 := by
  rw [labelled_attempt_reads36s,labelled_after_rejected69 H s k st why rejected_added,List.append_nil]

#print axioms labelled_after_rejected69
#print axioms labelled_attempt_rejected69
end PTOP.AspisPrivacyCertificate62
