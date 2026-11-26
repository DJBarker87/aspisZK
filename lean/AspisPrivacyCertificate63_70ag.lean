import AspisPrivacyCertificate63_70ae

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Marking a concatenation retains the original ordinal of every suffix
read. This is symbolic list induction, with no concrete trace reduction. -/
theorem mark_reads_append70 (attempt : Nat) (block : Block33) (left right : List (Bytes × State)) :
    ∀ start, markReads36s attempt block start (left ++ right) =
      markReads36s attempt block start left ++ markReads36s attempt block (start+left.length) right := by
  induction left with
  | nil => intro start; simp only [List.nil_append,markReads36s,List.length_nil,Nat.add_zero]
  | cons e left ih =>
    intro start
    rcases e with ⟨address,value⟩
    simp only [List.cons_append,markReads36s,List.length_cons,ih,Nat.add_assoc,Nat.add_comm 1]

/-- Split an actual marked segment without changing either its physical or
its block-local indices. ADDED facts are only the two literal decompositions. -/
theorem marked_subsegment70 (history before after : List ((Occurrence33 × Bytes) × State))
    (attempt : Nat) (block : Block33) (start : Nat) (reads localBefore selected localAfter : List (Bytes × State))
    (outer_added : history = before ++ markReads36s attempt block start reads ++ after)
    (inner_added : reads = localBefore ++ selected ++ localAfter) :
    ∃ selectedBefore selectedAfter,
      history = selectedBefore ++ markReads36s attempt block (start+localBefore.length) selected ++ selectedAfter ∧
      selectedBefore.length = before.length+localBefore.length := by
  refine ⟨before ++ markReads36s attempt block start localBefore,
    markReads36s attempt block (start+(localBefore++selected).length) localAfter ++ after,?_,?_⟩
  · rw [outer_added,inner_added,mark_reads_append70,mark_reads_append70]
    simp only [List.append_assoc]
  · simp only [List.length_append,mark_reads_length36s]

#print axioms mark_reads_append70
#print axioms marked_subsegment70
end PTOP.AspisPrivacyCertificate62
