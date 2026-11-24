import AspisRRSalt50Roots

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt50
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49

theorem completed_stage_consistent (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) :
    ∀ av ∈ (completed nodeC (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n).flatMap (RoundSalt46.eventReads nodeC x),
      av.2 = K av.1 := by
  simpa [completed, RoundSalt46.eventReads, SEvent.erase, allReads] using
    stage_reads_nodeC D tape h m y c id root K n 0 0 x

#print axioms completed_stage_consistent
end AspisRR.RoundSalt50
end
