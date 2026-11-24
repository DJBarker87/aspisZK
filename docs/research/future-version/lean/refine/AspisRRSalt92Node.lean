import AspisRRSalt83Index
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

/-- An observed node belongs to a specific completed stage at its absolute offset. -/
theorem visit_node_stage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j : Nat) (id : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : v.call.privateRun.eventAt j = some (.buildNode id t level index le re left right answer p c o)) :
    ∃ (y : Yc) (mid : State) (id' : CommitmentId) (root : State) (before after : List SEvent),
      let leaf := stageLeaf D tape v.history v.history.replies.length y mid id' root K
      let stage := completed nodeC (famT (stageFamily y)) id' leaf K 18
      stage ∈ RoundSalt82.visitStages D tape K v ∧
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      before.length ≤ j ∧
      (stage.map (shiftEvent before.length))[j - before.length]? =
        some (.buildNode id t level index le re left right answer p c o) ∧
      NodeReceipt.mk 0 j id t level index left right ∈
        (RoundSalt47.build nodeC leaf K 18 0 before.length).nodes 0 id' (famT (stageFamily y)) 0 := by
  have atEvents : (appendShifted [] (RoundSalt82.visitStages D tape K v))[j]? =
      some (.buildNode id t level index le re left right answer p c o) := by
    rw [← RoundSalt82.visit_events D tape C dec K v hv]
    exact hit
  obtain ⟨stage, mem, before, after, shape, lo, hi, localhit⟩ :=
    RoundSalt83.indexed_stage [] (RoundSalt82.visitStages D tape K v) j _ (by simp) atEvents
  obtain ⟨y,mid,id',root,eq⟩ := RoundSalt77.stage_list_shape D tape v.history K 18 _ _ stage mem
  subst stage
  have receipt := RoundSalt91.shifted_node_in_build nodeC (famT (stageFamily y)) id'
    (stageLeaf D tape v.history v.history.replies.length y mid id' root K) K
    (fun i => (stage_leaf_metadata D tape v.history _ y mid id' root K i).2.2.2)
    18 before.length (j - before.length) id t level index le re left right answer p c o localhit
  refine ⟨y,mid,id',root,before,after,mem,?_,lo,localhit,?_⟩
  · rw [RoundSalt82.visit_events D tape C dec K v hv]; exact shape
  · simpa only [Nat.add_sub_of_le lo] using receipt

#print axioms visit_node_stage
end AspisRR.RoundSalt92
end
