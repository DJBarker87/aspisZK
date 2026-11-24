import AspisRRSalt78Coverage
import AspisRRSalt56Marker

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt78
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74
open AspisRR.Round89 (cellCount)

theorem shifted_marker_unique (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height off : Nat)
    (id' : CommitmentId) (family' : Tree) (height' index : Nat) (root : State)
    (hit : SEvent.treeBuilt id' family' height' index root ∈
      (completed node family id leaf K height).map (shiftEvent off)) :
    id' = id ∧ family' = family ∧ height' = height ∧
      index = off + (cellCount height - 1) ∧ root = value node leaf K height 0 := by
  rw [completed_shift] at hit
  rcases List.mem_append.mp hit with hit | hit
  · exact False.elim (RoundSalt56.events_no_marker node family id leaf K height 0 off
      id' family' height' index root hit)
  · simpa only [List.mem_singleton, SEvent.treeBuilt.injEq] using hit

attribute [local irreducible] stageLists completed stageLeaf genI

-- The campaign visit and indexed-tree expressions require additional elaboration depth.
set_option maxRecDepth 4096 in
theorem visit_marker_reverse {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (id' : CommitmentId) (family' : Tree) (height' index : Nat) (root' : State)
    (hit : SEvent.treeBuilt id' family' height' index root' ∈ v.call.privateRun.events) :
    ∃ (y : Yc) (c : State) (id : CommitmentId) (root : State) (before after : List SEvent),
      let leaf := stageLeaf D tape v.history v.history.replies.length y c id root K
      let stage := completed nodeC (famT (stageFamily y)) id leaf K 18
      stage ∈ stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩ ∧
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      id' = id ∧ family' = famT (stageFamily y) ∧ height' = 18 ∧
      index = before.length + (cellCount 18 - 1) ∧ root' = value nodeC leaf K 18 0 ∧
      valid nodeC v.publicInput v.history v.call.privateRun id (famT (stageFamily y)) root 0
        (RoundSalt47.build nodeC leaf K 18 0 before.length) := by
  obtain ⟨y,c,id,root,before,after,mem,shape,hm⟩ := visit_event_reverse D tape C dec K v hv _ hit
  have unique := shifted_marker_unique nodeC (famT (stageFamily y)) id
    (stageLeaf D tape v.history v.history.replies.length y c id root K) K 18 before.length
    id' family' height' index root' hm
  refine ⟨y,c,id,root,before,after,mem,shape,unique.1,unique.2.1,unique.2.2.1,unique.2.2.2.1,unique.2.2.2.2,?_⟩
  apply RoundSalt74.embedded_shifted_valid nodeC (famT (stageFamily y)) id root
    (stageLeaf D tape v.history v.history.replies.length y c id root K) K v.publicInput v.history v.call.privateRun
  · exact stage_leaf_metadata D tape v.history _ y c id root K
  · exact RoundSalt75.visit_received D tape C dec K v hv
  · exact shape

#print axioms shifted_marker_unique
#print axioms visit_marker_reverse
end AspisRR.RoundSalt78
end
