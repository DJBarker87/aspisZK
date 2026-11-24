import AspisRRSalt50Consistency

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt50
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49

def stageRun (D : R3Data) (tape : RTape) (h : History) (m : Nat) (y : Yc)
    (c : State) (id : CommitmentId) (root : State) (K : Bytes → State) (n : Nat) : SRun :=
  ⟨[], completed nodeC (famT (stageFamily y)) id
    (stageLeaf D tape h m y c id root K) K n, none⟩

theorem stage_run_received (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (j i : Nat) :
    let l := stageLeaf D tape h m y c id root K i
    receivedAt nodeC x start (stageRun D tape h m y c id root K n) j l.address
      (K l.address) = l.label := by
  dsimp only
  rw [(stage_leaf_metadata D tape h m y c id root K i).2.2.2]
  exact received nodeC K x start _ agree
    (completed_stage_consistent D tape h m y c id root K n x) j _

#print axioms stage_run_received
end AspisRR.RoundSalt50
end
