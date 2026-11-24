import AspisRRSalt53Induction
import AspisRRSalt50Received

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

/-- The nodeC stage candidate is valid at every height in its completed run. -/
theorem stage_valid (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table) :
    let leaf := stageLeaf D tape h m y c id root K
    valid nodeC x start (stageRun D tape h m y c id root K n)
      id (famT (stageFamily y)) root 0 (RoundSalt47.build nodeC leaf K n 0 0) := by
  have metadata := stage_leaf_metadata D tape h m y c id root K
  have recvd := received nodeC K x start (stageRun D tape h m y c id root K n) agree
    (completed_stage_consistent D tape h m y c id root K n x)
  have p := embedded_valid nodeC (famT (stageFamily y)) id root
    (stageLeaf D tape h m y c id root K) K x start
    (stageRun D tape h m y c id root K n) metadata recvd n 0 []
    [.treeBuilt id (famT (stageFamily y)) n (AspisRR.Round89.cellCount n - 1)
      (value nodeC (stageLeaf D tape h m y c id root K) K n 0)] (by rfl)
  simpa using p

#print axioms stage_valid
end AspisRR.RoundSalt53
end
