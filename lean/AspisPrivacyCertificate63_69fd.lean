import AspisPrivacyCertificate63_69fa
import AspisPrivacyCertificate63_69es

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Sum of the three ACTUAL suffix block counts. No comparison premise. -/
theorem after_counts_total69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store) :
    (eval (nativeLabelHash36s H) (labelledAfter36s H s k st)).1.length =
      (afterCounts69 H s k st).1 + (afterCounts69 H s k st).2.1 + (afterCounts69 H s k st).2.2 := by
  unfold labelledAfter36s
  rw [labelled_prelude_record69,labelled_after_reads36s]
  simp only [List.length_append,mark_reads_length36s]
  rfl

/-- Every original prelude rejection has all THREE suffix counts zero.
ADDED branch is local; the two samplers may reject arbitrarily. -/
theorem after_counts_rejected69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (why : Rejection)
    (rejected_added : (eval H (preludeProgram14m
      (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Rejected why) :
    afterCounts69 H s k st = (0,0,0) := by
  have count_added := after_counts_total69 H s k st
  rw [labelled_after_rejected69 H s k st why rejected_added] at count_added
  apply Prod.ext
  · change (afterCounts69 H s k st).1 = 0
    simp only [List.length_nil] at count_added
    omega
  · apply Prod.ext <;> change _ = 0 <;> simp only [List.length_nil] at count_added <;> omega

#print axioms after_counts_total69
#print axioms after_counts_rejected69
end PTOP.AspisPrivacyCertificate62
