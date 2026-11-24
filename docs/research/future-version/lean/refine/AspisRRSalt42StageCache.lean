import AspisRRSalt41StageReads
import AspisRR87ReplayGuard

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt42
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt34
open AspisRR.RoundSalt35 AspisRR.RoundSalt39 AspisRR.RoundSalt41

/-- Replaying a stage's reads preserves cache agreement and records exactly
    those reads, even when addresses repeat or were already cached. -/
theorem stage_cache_replay (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) (s : Acc)
    (agree : TableAgrees K s.table) :
    let reads := (treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n i off).flatMap TreeEvent.reads
    TableAgrees K (reads.foldl readOne s).table ∧
      (reads.foldl readOne s).log = s.log ++ reads := by
  exact Round87.reads_exact K s _ agree
    (stage_reads_consistent D tape h m y c id root K n i off)

#print axioms stage_cache_replay
end AspisRR.RoundSalt42
end
