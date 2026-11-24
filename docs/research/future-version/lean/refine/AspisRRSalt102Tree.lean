import AspisRRSalt85Occurrence

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt102
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt85

/-- Every commit emitted by a generated subtree has the stage's tree. -/
theorem events_commit_tree (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height i off : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : SEvent.commit t l v p c o ∈ events node family id leaf K height i off) :
    t = family := by
  induction height generalizing i off with
  | zero =>
    simp only [events, List.mem_singleton, SEvent.commit.injEq] at hit
    exact hit.1
  | succ height ih =>
    simp only [events, List.mem_append, List.mem_singleton] at hit
    rcases hit with (hit | hit) | hit
    · exact ih (2*i) off hit
    · exact ih (2*i+1) (off + Round89.cellCount height) hit
    · cases hit

#print axioms events_commit_tree
end AspisRR.RoundSalt102
end
