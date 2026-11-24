import AspisRRSalt92Node
import AspisRRSalt92Identity
import AspisRRSalt80Marker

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
open AspisRR.Round89 (cellCount)

theorem shifted_node_identity (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height off j : Nat)
    (id' : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : ((completed node family id leaf K height).map (shiftEvent off))[j]? =
      some (.buildNode id' t level index le re left right answer p c o)) :
    id' = id ∧ t = family := by
  have hm := List.mem_of_getElem? hit
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hm
  cases e <;> simp_all [shiftEvent]
  rename_i a b d f g h x y z q r s
  simp only [completed, List.mem_append, List.mem_singleton] at he
  rcases he with he | he
  · exact events_node_identity node family id leaf K height 0 0 _ _ _ _ _ _ _ _ _ _ _ _ he
  · cases he

#print axioms shifted_node_identity
end AspisRR.RoundSalt92
end
