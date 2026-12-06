import AspisRRSalt39StageLeaf

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt41
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt34
open AspisRR.RoundSalt35 AspisRR.RoundSalt39

/-- Every read in an actual stage tree records the complete-oracle answer,
    including repeated addresses. -/
theorem stage_reads_consistent (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) :
    ∀ av ∈ (treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n i off).flatMap TreeEvent.reads,
      av.2 = K av.1 := by
  have replay := stage_replay D tape h m y c id root K n i off
  have consistent := FS.eval_consistent K
    (programT D.tag (addrC D tape h m y c) (Round176.HashTree.perfect n i))
  rw [replay] at consistent
  exact consistent

#print axioms stage_reads_consistent
end AspisRR.RoundSalt41
end
