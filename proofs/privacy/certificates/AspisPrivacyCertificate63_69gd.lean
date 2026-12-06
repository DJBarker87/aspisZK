import AspisPrivacyCertificate63_69fx
import AspisPrivacyCertificate63_69fd
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
/-- Prelude rejection tags, retaining their original distinct constructors. -/
def PreludeTag69 : PathClass21 → Prop
  | .inl .maskExhausted | .inl .dExhausted | .inr (.inl .entropyOS)
  | .inr (.inl .entropyZero) | .inr (.inl .reservation) => True
  | _ => False
/-- The tag predicate is exactly the existing native prelude-out predicate. -/
theorem prelude_tag_iff69 (o : AttemptOutcome21) :
    PreludeTag69 (pathClass21 o) ↔ PreludeOut42 o := by
  cases o with
  | refused why => cases why <;> rfl
  | terminal why => cases why <;> rfl
  | published pub => rfl
/-- Each original rejected prelude supplies its tag predicate. -/
theorem rejected_prelude_tag69 (why : Rejection) :
    PreludeTag69 (pathClass21 (preludeFailure21 why)) := by
  cases why <;> trivial
/-- An actual accepted prelude excludes every prelude rejection tag.
ADDED accepted outcome is a local actual branch fact. -/
theorem native_accepted_not_prelude_tag69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (ready : Ready)
    (accepted_added : (eval H (preludeProgram14m
      (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted ready) :
    ¬ PreludeTag69 (pathClass21 (eval H (attemptCode21 s k st)).2.outcome) := by
  rw [prelude_tag_iff69]
  exact accepted_not_prelude43 H s k st ready accepted_added
/-- Prelude rejection tags supply all three exact native suffix counts.
ADDED tag names the actual tag, with no entropy or count premise. -/
theorem native_prelude_tag_counts69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store)
    (tag_added : PreludeTag69 (pathClass21 (eval H (attemptCode21 s k st)).2.outcome)) :
    afterCounts69 H s k st = (0,0,0) := by
  obtain ⟨why,rejected_added,_⟩ := attempt_rejected43 H s k st ((prelude_tag_iff69 _).mp tag_added)
  exact after_counts_rejected69 H s k st why rejected_added
#print axioms prelude_tag_iff69
#print axioms rejected_prelude_tag69
#print axioms native_accepted_not_prelude_tag69
#print axioms native_prelude_tag_counts69
end PTOP.AspisPrivacyCertificate62
