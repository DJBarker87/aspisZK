import AspisRRSalt88Leaf
import AspisRRSalt54Coverage
import AspisRRSalt76Validity

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt89
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

attribute [local irreducible] RoundSalt82.visitStages stageLists completed stageLeaf appendShifted

/-- A selected occurrence is valid at its actual absolute offset. -/
theorem occurrence_valid {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (pre post : List (List SEvent)) (y : Yc) (mid : State) (id : CommitmentId) (root : State)
    (shape : RoundSalt82.visitStages D tape K v = pre ++
      completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y mid id root K) K 18 :: post) :
    valid nodeC v.publicInput v.history v.call.privateRun id (famT (stageFamily y)) root 0
      (RoundSalt47.build nodeC (stageLeaf D tape v.history v.history.replies.length y mid id root K)
        K 18 0 (appendShifted [] pre).length) := by
  let before := appendShifted [] pre
  obtain ⟨after, hafter⟩ := RoundSalt76.appendShifted_prefix
    (before ++ (completed nodeC (famT (stageFamily y)) id
      (stageLeaf D tape v.history v.history.replies.length y mid id root K) K 18).map
        (shiftEvent before.length)) post
  have hevents : v.call.privateRun.events = before ++
      (completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y mid id root K) K 18).map
        (shiftEvent before.length) ++ after := by
    rw [RoundSalt82.visit_events D tape C dec K v hv, shape, RoundSalt88.appendShifted_append]
    simpa only [appendShifted, List.append_assoc, before] using hafter
  apply RoundSalt74.embedded_shifted_valid nodeC (famT (stageFamily y)) id root
    (stageLeaf D tape v.history v.history.replies.length y mid id root K) K
    v.publicInput v.history v.call.privateRun
  · exact stage_leaf_metadata D tape v.history v.history.replies.length y mid id root K
  · exact RoundSalt75.visit_received D tape C dec K v hv
  · exact hevents

/-- Every leaf in the selected occurrence has its indexed visit receipt. -/
theorem occurrence_leaf_receipt {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (pre post : List (List SEvent)) (y : Yc) (mid : State) (id : CommitmentId) (root : State)
    (shape : RoundSalt82.visitStages D tape K v = pre ++
      completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y mid id root K) K 18 :: post)
    (j : Nat) (l : Leaf)
    (member : (j,l) ∈ (RoundSalt47.build nodeC
      (stageLeaf D tape v.history v.history.replies.length y mid id root K) K 18 0
      (appendShifted [] pre).length).leaves) :
    l.instanceId = id ∧ l.root = root ∧
      ∃ value p c o, v.call.privateRun.eventAt j = some (.commit (famT (stageFamily y)) l value p c o) ∧
        receivedAt nodeC v.publicInput v.history v.call.privateRun j l.address value = l.label := by
  exact RoundSalt54.covered_leaf_receipt nodeC v.publicInput v.history v.call.privateRun id
    (famT (stageFamily y)) root _ 0 j l (occurrence_valid D tape C dec K v hv pre post y mid id root shape) member

#print axioms occurrence_valid
#print axioms occurrence_leaf_receipt
end AspisRR.RoundSalt89
end
