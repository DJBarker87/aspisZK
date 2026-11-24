import AspisRRSalt40Build

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt41
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt40

/-- The zero-height candidate build is valid in the single-leaf fixture. -/
theorem stage_leaf_build_valid (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId)
    (K : Bytes → State) (x : Public) :
    let root := K (addrC D tape h m y c 0)
    let leaf := stageLeaf D tape h m y c id root K
    (stageBuild D.tag leaf K 0 0 0).valid x Provenance.empty.history
      (Round50.completedSingle (famT (stageFamily y)) (leaf 0))
      id (famT (stageFamily y)) root 0 := by
  dsimp only
  apply Round50.completed_single_valid
  · rfl
  · rfl

#print axioms stage_leaf_build_valid
end AspisRR.RoundSalt41
end
