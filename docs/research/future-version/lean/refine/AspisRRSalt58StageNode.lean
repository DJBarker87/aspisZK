import AspisRRSalt58Node

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt58
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.Round89 (cellCount)

/-- Every internal-node event in a nodeC stage belongs to its indexed build. -/
theorem stage_node_in_build (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n j : Nat) (id' : CommitmentId) (t : Tree)
    (level index le re : Nat) (left right answer : State) (p flag : Bool)
    (o : State × List Bytes)
    (hit : (stageRun D tape h m y c id root K n).eventAt j =
      some (.buildNode id' t level index le re left right answer p flag o)) :
    NodeReceipt.mk 0 j id' t level index left right ∈
      (RoundSalt47.build nodeC (stageLeaf D tape h m y c id root K)
        K n 0 0).nodes 0 id (famT (stageFamily y)) 0 := by
  change (completed nodeC (famT (stageFamily y)) id
    (stageLeaf D tape h m y c id root K) K n)[j]? = _ at hit
  simp only [completed, List.getElem?_append, events_length] at hit
  by_cases hj : j < cellCount n
  · simp only [hj, ↓reduceIte] at hit
    simpa only [Nat.zero_add] using node_in_build nodeC (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K
      (fun i => (stage_leaf_metadata D tape h m y c id root K i).2.2.2)
      n 0 0 j id' t level index le re left right answer p flag o hit
  · simp only [hj, ↓reduceIte] at hit
    cases hd : j - cellCount n with
    | zero => simp [hd] at hit
    | succ q => simp [hd] at hit

#print axioms stage_node_in_build
end AspisRR.RoundSalt58
end
