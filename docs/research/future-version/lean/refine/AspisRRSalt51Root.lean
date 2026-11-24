import AspisRRSalt50Roots
import AspisRRSalt50Received

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt51
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.Round89 (cellCount)

theorem completed_root (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) :
    (completed node family id leaf K n)[cellCount n - 1]? =
      some (rootEvent node family id leaf K n 0 0) := by
  have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
  simp only [completed, List.getElem?_append, events_length,
    show cellCount n - 1 < cellCount n by omega, ↓reduceIte, root_at_end]

theorem stage_root_receipt (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table) :
    let leaf := stageLeaf D tape h m y c id root K
    let family := famT (stageFamily y)
    let b := RoundSalt47.build nodeC leaf K (n+1) 0 0
    (stageRun D tape h m y c id root K (n+1)).eventAt b.event =
      some (rootEvent nodeC family id leaf K (n+1) 0 0) ∧
    b.root = value nodeC leaf K (n+1) 0 ∧
    receivedAt nodeC x start (stageRun D tape h m y c id root K (n+1)) b.event
      (nodeC (value nodeC leaf K n 0) (value nodeC leaf K n 1))
      (value nodeC leaf K (n+1) 0) = value nodeC leaf K (n+1) 0 := by
  dsimp only
  constructor
  · simpa [stageRun, SRun.eventAt, RoundSalt47.build_event] using
      (completed_root nodeC (famT (stageFamily y)) id
        (stageLeaf D tape h m y c id root K) K (n+1))
  constructor
  · rfl
  · change receivedAt nodeC x start _ _ _ (K (nodeC
        (value nodeC (stageLeaf D tape h m y c id root K) K n 0)
        (value nodeC (stageLeaf D tape h m y c id root K) K n 1))) = _
    exact received nodeC K x start _ agree
      (completed_stage_consistent D tape h m y c id root K (n+1) x) _ _

#print axioms completed_root
#print axioms stage_root_receipt
end AspisRR.RoundSalt51
end
