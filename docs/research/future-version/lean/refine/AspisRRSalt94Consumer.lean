import AspisRRSalt94Coverage
import AspisRRSalt55Consumer

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt94
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

attribute [local irreducible] RoundSalt82.visitStages stageLists completed stageLeaf appendShifted

/-- The complete parameterised tree consumer holds at every installed nodeC visit. -/
theorem visit_wellFormedTree {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) :
    RoundSalt55.WellFormedTree nodeC v.publicInput v.history v.call.privateRun := by
  refine ⟨?_, RoundSalt92.visit_node_consumer D tape C dec K v hv, RoundSalt90.visit_marker_consumer D tape C dec K v hv⟩
  intro t l saved
  obtain ⟨j,done,height,event,pre,post,y,mid,id,r,marker,shape,localmarker,member,coverage⟩ :=
    RoundSalt93.saved_selected_coverage D tape C dec K v hv t l saved
  obtain ⟨li,lr,val,p,c,o,hit,received⟩ := coverage j l member
  obtain ⟨ev, marker0⟩ := RoundSalt87.unshift_marker _ _ l.instanceId t height event l.root
    (List.mem_of_getElem? localmarker)
  have marker_eq : SEvent.treeBuilt l.instanceId t height ev l.root =
      .treeBuilt id (famT (stageFamily y)) 18
        (AspisRR.Round89.cellCount 18 - 1)
        (value nodeC (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 0) := by
    simp only [completed, List.mem_append, List.mem_singleton] at marker0
    rcases marker0 with h | h
    · exact False.elim (RoundSalt56.events_no_marker _ _ _ _ _ _ _ _ _ _ _ _ _ h)
    · exact h
  have teq : t = famT (stageFamily y) := (SEvent.treeBuilt.inj marker_eq).2.1
  have rooteq : value nodeC (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 0 = l.root :=
    (SEvent.treeBuilt.inj marker_eq).2.2.2.2.symm
  let b := RoundSalt47.build nodeC (stageLeaf D tape v.history v.history.replies.length y mid id r K)
    K 18 0 (appendShifted [] pre).length
  have br : b.root = l.root := by
    dsimp only [b]
    rw [RoundSalt47.build_root nodeC _ K
      (fun i => (stage_leaf_metadata D tape v.history _ y mid id r K i).2.2.2), rooteq]
  have good := RoundSalt89.occurrence_valid D tape C dec K v hv pre post y mid id r shape
  let off := (appendShifted [] pre).length
  let d := off + AspisRR.Round89.cellCount 18
  have be : b.event = off + (AspisRR.Round89.cellCount 18 - 1) := by
    dsimp only [b, off]
    rw [RoundSalt47.build_event]
    have pos : 0 < AspisRR.Round89.cellCount 18 := by
      change 0 < AspisRR.Round89.cellCount (17+1)
      simp only [AspisRR.Round89.cellCount]
      omega
    omega
  obtain ⟨after, hafter⟩ := RoundSalt76.appendShifted_prefix
    (appendShifted [] pre ++ (completed nodeC (famT (stageFamily y)) id
      (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18).map
        (shiftEvent off)) post
  have hevents : v.call.privateRun.events = appendShifted [] pre ++
      (completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18).map
        (shiftEvent off) ++ after := by
    rw [RoundSalt82.visit_events D tape C dec K v hv, shape, RoundSalt88.appendShifted_append]
    simpa only [appendShifted, List.append_assoc, off] using hafter
  have markerCanon : v.call.privateRun.eventAt d =
      some (.treeBuilt id (famT (stageFamily y)) 18 b.event l.root) := by
    rw [be, ← rooteq]
    dsimp only [d, off]
    rw [SRun.eventAt, hevents, RoundSalt74.completed_shift]
    simp only [List.append_assoc, List.getElem?_append, List.length_append, events_length]
    simp [off]
  subst id
  subst r
  subst t
  refine ⟨18, b, d, br, good, ?_, markerCanon, ?_⟩
  · exact RoundSalt83.visit_marker_ordered D tape C dec K v hv d l.instanceId
      (famT (stageFamily y)) 18 b.event l.root markerCanon
  · intro k q
    constructor
    · rintro ⟨value',p',c',o',commit,same⟩
      exact selected_all_commits D tape C dec K v hv pre post y mid l.instanceId l.root
        done (famT (stageFamily y)) height event l.root shape localmarker
        k (famT (stageFamily y)) q value' p' c' o' same commit marker
    · intro hq
      obtain ⟨qi,qr,value',p',c',o',commit,rec⟩ := coverage k q hq
      exact ⟨value',p',c',o',commit,qi⟩

#print axioms visit_wellFormedTree
end AspisRR.RoundSalt94
end
