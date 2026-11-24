import AspisRRSalt93Saved
import AspisRRSalt89Selected


set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt93
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74

attribute [local irreducible] RoundSalt82.visitStages stageLists completed stageLeaf appendShifted

/-- A saved leaf has a marker-selected stage containing it, and every leaf in that stage has a receipt. -/
theorem saved_selected_coverage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (j done height event : Nat) (pre post : List (List SEvent))
      (y : Yc) (mid : State) (id : CommitmentId) (r : State),
      let leaf := stageLeaf D tape v.history v.history.replies.length y mid id r K
      let stage := completed nodeC (famT (stageFamily y)) id leaf K 18
      let b := RoundSalt47.build nodeC leaf K 18 0 (appendShifted [] pre).length
      v.call.privateRun.eventAt done = some (.treeBuilt l.instanceId t height event l.root) ∧
      RoundSalt82.visitStages D tape K v = pre ++ stage :: post ∧
      (stage.map (shiftEvent (appendShifted [] pre).length))[done - (appendShifted [] pre).length]? =
        some (.treeBuilt l.instanceId t height event l.root) ∧
      (j,l) ∈ b.leaves ∧
      ∀ k q, (k,q) ∈ b.leaves → q.instanceId = id ∧ q.root = r ∧
        ∃ value p c o, v.call.privateRun.eventAt k = some (.commit (famT (stageFamily y)) q value p c o) ∧
          receivedAt nodeC v.publicInput v.history v.call.privateRun k q.address value = q.label := by
  obtain ⟨done,height,event,marker⟩ := saved_marker D tape C dec K v hv t l saved
  obtain ⟨value,p,c,o,mem⟩ := saved
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  change v.call.privateRun.eventAt j = some (.commit t l value p c o) at hit
  obtain ⟨pre,post,y,mid,id,r,shape,localmarker,member,coverage⟩ :=
    RoundSalt89.selected_build_leaf_coverage D tape C dec K v hv j done t l value p c o
      t height event l.root hit marker
  exact ⟨j,done,height,event,pre,post,y,mid,id,r,marker,shape,localmarker,member,coverage⟩

#print axioms saved_selected_coverage
end AspisRR.RoundSalt93
end
