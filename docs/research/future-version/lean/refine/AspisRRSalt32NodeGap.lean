import AspisRRSalt26Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt32
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt25

/-- A stage's existing saves have no internal-node events. -/
theorem stage_no_node (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (s : RoundSalt26.Stage) (id : CommitmentId) (t : Tree)
    (level index leftEvent rightEvent : Nat) (left right answer : State)
    (pole commit : Bool) (origin : State × List Bytes) :
    SEvent.buildNode id t level index leftEvent rightEvent left right answer pole commit origin ∉
      RoundSalt26.saves D tape h m s := by
  simp [RoundSalt26.saves, stageSaves]

/-- Appending a completion marker to the existing saves cannot create a root node. -/
theorem marker_only_no_node (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (s : RoundSalt26.Stage) (mid id : CommitmentId) (mt t : Tree)
    (height rootEvent level index leftEvent rightEvent : Nat) (root left right answer : State)
    (pole commit : Bool) (origin : State × List Bytes) :
    SEvent.buildNode id t level index leftEvent rightEvent left right answer pole commit origin ∉
      (RoundSalt26.saves D tape h m s ++ [.treeBuilt mid mt height rootEvent root]) := by
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact ⟨stage_no_node D tape h m s id t level index leftEvent rightEvent left right answer pole commit origin,
    by intro eq; cases eq⟩

#print axioms stage_no_node
#print axioms marker_only_no_node
end AspisRR.RoundSalt32
end
