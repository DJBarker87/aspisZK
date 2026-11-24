import AspisRRSalt57Leaf

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt57
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.Round89 (cellCount)

/-- A commit observed in a nodeC stage belongs to its indexed build. -/
theorem stage_commit_in_build (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n j : Nat) (t : Tree) (l : Leaf) (v : State)
    (p flag : Bool) (o : State × List Bytes)
    (hit : (stageRun D tape h m y c id root K n).eventAt j =
      some (.commit t l v p flag o)) :
    (j,l) ∈ (RoundSalt47.build nodeC (stageLeaf D tape h m y c id root K)
      K n 0 0).leaves := by
  change (completed nodeC (famT (stageFamily y)) id
    (stageLeaf D tape h m y c id root K) K n)[j]? = _ at hit
  simp only [completed, List.getElem?_append, events_length] at hit
  by_cases hj : j < cellCount n
  · simp only [hj, ↓reduceIte] at hit
    simpa only [Nat.zero_add] using commit_in_build nodeC (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n 0 0 j t l v p flag o hit
  · simp only [hj, ↓reduceIte] at hit
    cases hd : j - cellCount n with
    | zero => simp [hd] at hit
    | succ q => simp [hd] at hit

#print axioms stage_commit_in_build
end AspisRR.RoundSalt57
end
