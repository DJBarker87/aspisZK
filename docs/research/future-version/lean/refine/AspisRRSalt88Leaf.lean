import AspisRRSalt88Offset
import AspisRRSalt57Leaf

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt88
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74
open AspisRR.Round89 (cellCount)

theorem shifted_commit_in_build (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height off j : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : ((completed node family id leaf K height).map (shiftEvent off))[j]? =
      some (.commit t l v p c o)) :
    (off+j,l) ∈ (RoundSalt47.build node leaf K height 0 off).leaves := by
  rw [RoundSalt74.completed_shift] at hit
  simp only [List.getElem?_append, events_length] at hit
  by_cases hj : j < cellCount height
  · simp only [hj, ↓reduceIte] at hit
    exact RoundSalt57.commit_in_build node family id leaf K height 0 off j t l v p c o hit
  · simp only [hj, ↓reduceIte] at hit
    cases hd : j - cellCount height with
    | zero => simp [hd] at hit
    | succ q => simp [hd] at hit

attribute [local irreducible] RoundSalt82.visitStages stageLists completed stageLeaf appendShifted

/-- A same-identifier marker selects a build containing the absolute commit index. -/
theorem visit_commit_in_marker_build {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j done : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool)
    (o : State × List Bytes) (family : Tree) (height rootEvent : Nat) (root : State)
    (hc : v.call.privateRun.eventAt j = some (.commit t l value p c o))
    (hm : v.call.privateRun.eventAt done = some (.treeBuilt l.instanceId family height rootEvent root)) :
    ∃ (pre post : List (List SEvent)) (y : Yc) (mid : State) (id : CommitmentId) (r : State),
      let stage := completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18
      RoundSalt82.visitStages D tape K v = pre ++ stage :: post ∧
      (stage.map (shiftEvent (appendShifted [] pre).length))[done - (appendShifted [] pre).length]? =
        some (.treeBuilt l.instanceId family height rootEvent root) ∧
      (j,l) ∈ (RoundSalt47.build nodeC
        (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 0
          (appendShifted [] pre).length).leaves := by
  obtain ⟨pre,stage,post,eq,lo,_,commit,marker⟩ :=
    visit_commit_marker_offset D tape C dec K v hv j done t l value p c o family height rootEvent root hc hm
  have mem : stage ∈ RoundSalt82.visitStages D tape K v := by rw [eq]; simp
  have mem' := mem
  unfold RoundSalt82.visitStages at mem'
  obtain ⟨y,mid,id,r,shape⟩ := RoundSalt77.stage_list_shape D tape v.history K 18 _ _ stage mem'
  subst stage
  refine ⟨pre,post,y,mid,id,r,eq,marker,?_⟩
  have h := shifted_commit_in_build nodeC (famT (stageFamily y)) id
    (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18
    (appendShifted [] pre).length (j - (appendShifted [] pre).length) t l value p c o commit
  have index : (appendShifted [] pre).length + (j - (appendShifted [] pre).length) = j := by omega
  simpa only [index] using h

#print axioms shifted_commit_in_build
#print axioms visit_commit_in_marker_build
end AspisRR.RoundSalt88
end
