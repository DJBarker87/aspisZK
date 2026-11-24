import AspisRRSalt53Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt53
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.Round89 (cellCount)

/-- The completed stage has a valid indexed root before its completion marker. -/
theorem stage_marker_valid (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table) :
    let leaf := stageLeaf D tape h m y c id root K
    let b := RoundSalt47.build nodeC leaf K n 0 0
    b.event = cellCount n - 1 ∧ b.root = value nodeC leaf K n 0 ∧
    valid nodeC x start (stageRun D tape h m y c id root K n)
      id (famT (stageFamily y)) root 0 b ∧ b.event < cellCount n ∧
    (stageRun D tape h m y c id root K n).eventAt (cellCount n) =
      some (.treeBuilt id (famT (stageFamily y)) n b.event b.root) := by
  dsimp only
  have labels : ∀ i, (stageLeaf D tape h m y c id root K i).label =
      K (stageLeaf D tape h m y c id root K i).address :=
    fun i => (stage_leaf_metadata D tape h m y c id root K i).2.2.2
  have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
  have ev := RoundSalt47.build_event nodeC (stageLeaf D tape h m y c id root K) K n 0 0
  have rt := RoundSalt47.build_root nodeC (stageLeaf D tape h m y c id root K) K labels n 0 0
  simp only [Nat.zero_add] at ev
  refine ⟨ev, rt, stage_valid D tape h start m y c id root K n x agree, ?_, ?_⟩
  · rw [ev]; omega
  · rw [ev, rt]
    exact marker_nodeC (famT (stageFamily y)) id _ K n

#print axioms stage_marker_valid
end AspisRR.RoundSalt53
end
