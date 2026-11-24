import AspisRRSalt55Consumer

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt55
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.Round89 (cellCount)

/-- A completed stage provides the consumer's marker witness when the
    advertised leaf root is the root computed by the stage. -/
theorem stage_marker_witness (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (root_eq : value nodeC (stageLeaf D tape h m y c id root K) K n 0 = root) :
    ∃ b : Round50.TreeBuild n,
      b.event = cellCount n - 1 ∧ b.root = root ∧
      valid nodeC x start (stageRun D tape h m y c id root K n)
        id (famT (stageFamily y)) root 0 b ∧ b.event < cellCount n ∧
      (stageRun D tape h m y c id root K n).eventAt (cellCount n) =
        some (.treeBuilt id (famT (stageFamily y)) n b.event root) := by
  have p := RoundSalt53.stage_marker_valid D tape h start m y c id root K n x agree
  dsimp only at p
  refine ⟨_, p.1, ?_, p.2.2.1, p.2.2.2.1, ?_⟩
  · exact p.2.1.trans root_eq
  · simpa only [p.2.1, root_eq] using p.2.2.2.2

#print axioms stage_marker_witness
end AspisRR.RoundSalt55
end
