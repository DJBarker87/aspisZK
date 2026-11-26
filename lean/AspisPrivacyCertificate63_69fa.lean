import AspisPrivacyCertificate63_69et

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33

/-- The three actual suffix read counts; no alternate execution or labels. -/
def afterCounts69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store) : Nat × Nat × Nat :=
  let b := backbone21 s
  let d := attemptData7 b.data k st
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  ((afterPrefixResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r).1.length,
   (afterArithmeticResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 r).1.length,
   (afterOpeningResult36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r).1.length)

/-- Scalar count equality suffices for COMPLETE ordered suffix labels.
The actual record erasure is supplied. ADDED count equality is explicitly
local and is not a compatibility or stability theorem. -/
theorem after_labels_of_counts69 {C D C' D' : Type} (H H' : Hash)
    (s : CallInputs21 C D) (s' : CallInputs21 C' D') (k : Nat) (st st' : Store)
    (counts_added : afterCounts69 H s k st = afterCounts69 H' s' k st') :
    (eval (nativeLabelHash36s H) (labelledAfter36s H s k st)).1.map (fun e => e.1.1) =
      (eval (nativeLabelHash36s H') (labelledAfter36s H' s' k st')).1.map (fun e => e.1.1) := by
  have prefix_added := congrArg Prod.fst counts_added
  have arithmetic_added := congrArg (fun q : Nat × Nat × Nat => q.2.1) counts_added
  have opening_added := congrArg (fun q : Nat × Nat × Nat => q.2.2) counts_added
  unfold labelledAfter36s
  rw [labelled_prelude_record69,labelled_prelude_record69,
    labelled_after_reads36s,labelled_after_reads36s]
  exact after_labels_from_counts69 k _ _ _ _ _ _ prefix_added arithmetic_added opening_added

#print axioms after_labels_of_counts69
end PTOP.AspisPrivacyCertificate62
