import AspisPrivacyCertificate63_69eq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Pure three-block suffix comparison. ADDED facts are the three scalar
read counts; no answer, address or semantic equality is asserted. -/
theorem after_labels_from_counts69 (k : Nat)
    (p a o p' a' o' : List (Bytes × State))
    (prefix_count_added : p.length = p'.length)
    (arithmetic_count_added : a.length = a'.length)
    (opening_count_added : o.length = o'.length) :
    (markReads36s k .prefixTranscript 0 p ++ markReads36s k .arithmetic 0 a ++
      markReads36s k .opening 0 o).map (fun e => e.1.1) =
    (markReads36s k .prefixTranscript 0 p' ++ markReads36s k .arithmetic 0 a' ++
      markReads36s k .opening 0 o').map (fun e => e.1.1) := by
  simp only [List.map_append,mark_labels_length68 k .prefixTranscript p p' prefix_count_added 0,
    mark_labels_length68 k .arithmetic a a' arithmetic_count_added 0,
    mark_labels_length68 k .opening o o' opening_count_added 0]

/-- Actual attempt labels are the concatenation of the prelude and suffix
labels. ADDED comparisons are explicit local parts, not compatibility. -/
theorem attempt_labels_from_parts69 {C D C' D' : Type} (H H' : Hash)
    (s : CallInputs21 C D) (s' : CallInputs21 C' D') (k : Nat) (st st' : Store)
    (prelude_added : (eval (nativeLabelHash36s H) (labelledPrelude36s s k st)).1.map (fun e => e.1.1) =
      (eval (nativeLabelHash36s H') (labelledPrelude36s s' k st')).1.map (fun e => e.1.1))
    (after_added : (eval (nativeLabelHash36s H) (labelledAfter36s H s k st)).1.map (fun e => e.1.1) =
      (eval (nativeLabelHash36s H') (labelledAfter36s H' s' k st')).1.map (fun e => e.1.1)) :
    (eval (nativeLabelHash36s H) (attempt33 s k st)).1.map (fun e => e.1.1) =
      (eval (nativeLabelHash36s H') (attempt33 s' k st')).1.map (fun e => e.1.1) := by
  rw [labelled_attempt_reads36s,labelled_attempt_reads36s,List.map_append,List.map_append,
    prelude_added,after_added]

#print axioms after_labels_from_counts69
#print axioms attempt_labels_from_parts69
end PTOP.AspisPrivacyCertificate62
