import AspisPrivacyCertificate63_69cr

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Different sampler seeds with the same counter-indexed block answers
have the same candidate, cursor and read count, for every starting cursor.
ADDED block equality is a local sampler input; no all-safe restriction. -/
theorem next_same_blocks69 (H H' : Hash) (source source' : Bool) (seed seed' : State)
    (blocks_added : ∀ c, answer H (.expand source seed c) = answer H' (.expand source' seed' c))
    (s : Cursor) :
    let left := next H source seed s
    let right := next H' source' seed' s
    (left.1,left.2.1,left.2.2.length) = (right.1,right.2.1,right.2.2.length) := by
  dsimp only
  unfold next
  split
  · simp only [blocks_added,List.length_cons,List.length_nil]
  · rfl

#print axioms next_same_blocks69
end PTOP.AspisPrivacyCertificate62
