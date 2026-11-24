import AspisRRSalt58Node
import AspisRRSalt74Shift

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt91
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.RoundSalt74
open AspisRR.Round89 (cellCount)

/-- A shifted completed stage preserves the absolute receipt of a node event. -/
theorem shifted_node_in_build (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State)
    (labels : ∀ i, (leaf i).label = K (leaf i).address)
    (height off j : Nat) (id' : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : ((completed node family id leaf K height).map (shiftEvent off))[j]? =
      some (.buildNode id' t level index le re left right answer p c o)) :
    NodeReceipt.mk 0 (off+j) id' t level index left right ∈
      (RoundSalt47.build node leaf K height 0 off).nodes 0 id family 0 := by
  rw [RoundSalt74.completed_shift] at hit
  simp only [List.getElem?_append, events_length] at hit
  by_cases hj : j < cellCount height
  · simp only [hj, ↓reduceIte] at hit
    exact RoundSalt58.node_in_build node family id leaf K labels height 0 off j
      id' t level index le re left right answer p c o hit
  · simp only [hj, ↓reduceIte] at hit
    cases hd : j - cellCount height with
    | zero => simp [hd] at hit
    | succ q => simp [hd] at hit

#print axioms shifted_node_in_build
end AspisRR.RoundSalt91
end
