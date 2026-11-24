import AspisRRSalt91Node

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt92
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- A generated node records its stage identifier and family. -/
theorem events_node_identity (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height i off : Nat)
    (id' : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : SEvent.buildNode id' t level index le re left right answer p c o ∈
      events node family id leaf K height i off) : id' = id ∧ t = family := by
  induction height generalizing i off with
  | zero => simp [events] at hit
  | succ height ih =>
    simp only [events, List.mem_append, List.mem_singleton] at hit
    rcases hit with (hit | hit) | hit
    · exact ih (2*i) off hit
    · exact ih (2*i+1) (off + AspisRR.Round89.cellCount height) hit
    · cases hit
      exact ⟨rfl, rfl⟩

#print axioms events_node_identity
end AspisRR.RoundSalt92
end
