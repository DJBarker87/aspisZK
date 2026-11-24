import AspisRRSalt102Tree
import AspisRRSalt102Coordinate

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt102
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74 AspisRR.RoundSalt85

/-- A shifted commit in a completed stage retains that stage's tree. -/
theorem shifted_commit_tree (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height off j : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : ((completed node family id leaf K height).map (shiftEvent off))[j]? =
      some (.commit t l v p c o)) : t = family := by
  rw [RoundSalt74.completed_shift] at hit
  simp only [List.getElem?_append, events_length] at hit
  by_cases hj : j < Round89.cellCount height
  · simp only [hj, ↓reduceIte] at hit
    exact events_commit_tree node family id leaf K height 0 off t l v p c o
      (List.mem_of_getElem? hit)
  · simp only [hj, ↓reduceIte] at hit
    cases hd : j - Round89.cellCount height with
    | zero => simp [hd] at hit
    | succ q => simp [hd] at hit

#print axioms shifted_commit_tree
end AspisRR.RoundSalt102
end
