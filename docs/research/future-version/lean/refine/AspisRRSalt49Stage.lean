import AspisRRSalt49Visit
import AspisRRSalt36Tree

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt49
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48
open AspisRR.Round89 (cellCount)

theorem events_length (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    (events node family id leaf K n i off).length = cellCount n := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih => simp only [events, List.length_append, List.length_singleton, ih, cellCount]

def completed (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) : List SEvent :=
  events node family id leaf K n 0 0 ++
    [.treeBuilt id family n (cellCount n - 1) (value node leaf K n 0)]

theorem marker_nodeC (family : Tree) (id : CommitmentId) (leaf : Nat → Leaf)
    (K : Bytes → State) (n : Nat) :
    (completed nodeC family id leaf K n)[cellCount n]? =
      some (.treeBuilt id family n (cellCount n - 1) (value nodeC leaf K n 0)) := by
  simp [completed, ← events_length nodeC family id leaf K n 0 0]

theorem completed_replay_nodeC (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) (x : Public) :
    eval K (program nodeC (fun j => (leaf j).address) n 0) =
      ((completed nodeC family id leaf K n).flatMap (eventReads nodeC x),
       value nodeC leaf K n 0) := by
  rw [replay nodeC family id leaf K n 0 0 x]
  simp [completed, RoundSalt46.eventReads, SEvent.erase, allReads]

theorem stage_leaf_build_valid_nodeC (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId)
    (K : Bytes → State) (x : Public) :
    let root := K (addrC D tape h m y c 0)
    let leaf := stageLeaf D tape h m y c id root K
    valid nodeC x Provenance.empty.history
      (Round50.completedSingle (famT (stageFamily y)) (leaf 0))
      id (famT (stageFamily y)) root 0 (RoundSalt47.build nodeC leaf K 0 0 0) := by
  dsimp only [RoundSalt47.build, valid]
  exact ⟨rfl,rfl,rfl,_,false,false,_,rfl,rfl⟩

#print axioms events_length
#print axioms marker_nodeC
#print axioms completed_replay_nodeC
#print axioms stage_leaf_build_valid_nodeC
end AspisRR.RoundSalt49
end
