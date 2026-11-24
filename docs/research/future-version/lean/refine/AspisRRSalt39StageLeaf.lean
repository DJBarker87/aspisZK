import AspisRRSalt38LeafValidity
import AspisRRSalt11Code

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt39
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt34 AspisRR.RoundSalt35

def stageFamily (y : Yc) : Nat := if y.s % 3 = 0 then 0 else if y.s % 3 = 1 then 1 else 2

def stagePayload (D : R3Data) (m : Nat) (y : Yc) (c : State) : Nat → Bytes :=
  if y.s % 3 = 0 then D.payW m (y.s / 3) 0 []
  else if y.s % 3 = 1 then D.payW m (y.s / 3) 1 [y.r0]
  else D.payW m (y.s / 3) 2 [y.r0,y.r1,c]

def stageLeaf (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (i : Nat) : Leaf :=
  { instanceId := id, root := root, position := i,
    tag := Round84.treeTag (famT (stageFamily y)), payload := stagePayload D m y c i,
    salt := salt3 D tape h m (y.s / 3) (stageFamily y) i,
    label := K (addrC D tape h m y c i) }

theorem stage_leaf_address (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (i : Nat) :
    (stageLeaf D tape h m y c id root K i).address = addrC D tape h m y c i := by
  by_cases h0 : y.s % 3 = 0
  · simp [stageLeaf, Leaf.address, stageFamily, stagePayload, addrC, famAddr, h0]
  · by_cases h1 : y.s % 3 = 1 <;>
      simp [stageLeaf, Leaf.address, stageFamily, stagePayload, addrC, famAddr, h0, h1]

theorem stage_leaf_metadata (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (i : Nat) :
    let l := stageLeaf D tape h m y c id root K i
    l.instanceId = id ∧ l.root = root ∧ l.position = i ∧ l.label = K l.address := by
  exact ⟨rfl, rfl, rfl, congrArg K (stage_leaf_address D tape h m y c id root K i).symm⟩

/-- Stage replay keeps the exact genR3 tree read sequence and result. -/
theorem stage_replay (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) :
    eval K (programT D.tag (addrC D tape h m y c) (Round176.HashTree.perfect n i)) =
      ((treeEvents D.tag (famT (stageFamily y)) id (stageLeaf D tape h m y c id root K) K n i off).flatMap TreeEvent.reads,
       treeValue D.tag (stageLeaf D tape h m y c id root K) K n i) := by
  rw [← stage_program]
  have eq : (fun j => (stageLeaf D tape h m y c id root K j).address) = addrC D tape h m y c := by
    funext j
    exact stage_leaf_address D tape h m y c id root K j
  rw [← eq]
  exact tree_replay _ _ _ _ _ _ _ _

#print axioms stage_leaf_address
#print axioms stage_leaf_metadata
#print axioms stage_replay
end AspisRR.RoundSalt39
end
