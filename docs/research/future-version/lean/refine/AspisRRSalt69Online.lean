import AspisRRSalt69Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt69
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt62 AspisRR.RoundSalt64
open AspisRR.Round89 (cellCount)

/-- Online execution discards the template labels and records oracle answers. -/
theorem online_labels (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    online node family id (fun j => {leaf j with label := K (leaf j).address}) n i off =
      online node family id leaf n i off := by
  induction n generalizing i off with
  | zero => simp [online, Leaf.address]
  | succ n ih => simp only [online, ih]

theorem stage_template (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (K : Bytes → State) (root : State) :
    corrected (stageLeaf D tape h m y c id 0 (fun _ => 0)) K root =
      stageLeaf D tape h m y c id root K := by
  funext i
  have ha := stage_leaf_address D tape h m y c id 0 (fun _ => 0) i
  simp only [stageLeaf, Leaf.address] at ha
  simp [corrected, stageLeaf, Leaf.address, ha]

#print axioms stage_template
#print axioms online_labels
end AspisRR.RoundSalt69
end
