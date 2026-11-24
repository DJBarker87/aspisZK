import AspisRRSalt83Index
import AspisRRSalt56Unique

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt83
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74
open AspisRR.Round89 (cellCount)

theorem shifted_marker_at (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height off pos : Nat)
    (id' : CommitmentId) (family' : Tree) (height' rootEvent : Nat) (root : State)
    (hit : ((completed node family id leaf K height).map (shiftEvent off))[pos]? =
      some (.treeBuilt id' family' height' rootEvent root)) :
    pos = cellCount height ∧ id' = id ∧ family' = family ∧ height' = height ∧
      rootEvent = off + (cellCount height - 1) ∧ root = value node leaf K height 0 := by
  rw [RoundSalt74.completed_shift] at hit
  by_cases h : pos < cellCount height
  · have m : SEvent.treeBuilt id' family' height' rootEvent root ∈
        events node family id leaf K height 0 off := by
      apply List.mem_of_getElem?
      simpa only [List.getElem?_append, events_length, h, ↓reduceIte] using hit
    exact False.elim (RoundSalt56.events_no_marker node family id leaf K height 0 off
      id' family' height' rootEvent root m)
  · simp only [List.getElem?_append, events_length, h, ↓reduceIte] at hit
    have eq : pos = cellCount height := by
      by_contra ne
      have none : ([SEvent.treeBuilt id family height (off + (cellCount height - 1))
          (value node leaf K height 0)])[pos - cellCount height]? = none :=
        List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
      rw [none] at hit
      contradiction
    subst pos
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, SEvent.treeBuilt.injEq] at hit
    exact ⟨rfl, hit.1.symm, hit.2.1.symm, hit.2.2.1.symm, hit.2.2.2.1.symm, hit.2.2.2.2.symm⟩

theorem visit_marker_index {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (done : Nat) (id : CommitmentId) (t : Tree) (height rootEvent : Nat) (root : State)
    (hit : v.call.privateRun.eventAt done = some (.treeBuilt id t height rootEvent root)) :
    ∃ (y : Yc) (c : State) (id' : CommitmentId) (root' : State) (before after : List SEvent),
      let leaf := stageLeaf D tape v.history v.history.replies.length y c id' root' K
      let stage := completed nodeC (famT (stageFamily y)) id' leaf K 18
      stage ∈ RoundSalt82.visitStages D tape K v ∧
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      done = before.length + cellCount 18 ∧ id = id' ∧ t = famT (stageFamily y) ∧
      height = 18 ∧ rootEvent = before.length + (cellCount 18 - 1) ∧
      root = value nodeC leaf K 18 0 := by
  have atEvents : (appendShifted [] (RoundSalt82.visitStages D tape K v))[done]? =
      some (.treeBuilt id t height rootEvent root) := by
    rw [← RoundSalt82.visit_events D tape C dec K v hv]
    exact hit
  obtain ⟨stage, mem, before, after, shape, lo, hi, localhit⟩ :=
    indexed_stage [] (RoundSalt82.visitStages D tape K v) done _ (by simp) atEvents
  obtain ⟨y,c,id',root',eq⟩ := RoundSalt77.stage_list_shape D tape v.history K 18 _ _ stage mem
  subst stage
  have marker := shifted_marker_at nodeC (famT (stageFamily y)) id'
    (stageLeaf D tape v.history v.history.replies.length y c id' root' K) K 18 before.length
    (done - before.length) id t height rootEvent root localhit
  refine ⟨y,c,id',root',before,after,mem,?_,?_,marker.2⟩
  · rw [RoundSalt82.visit_events D tape C dec K v hv]; exact shape
  · omega

theorem visit_marker_ordered {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (done : Nat) (id : CommitmentId) (t : Tree) (height rootEvent : Nat) (root : State)
    (hit : v.call.privateRun.eventAt done = some (.treeBuilt id t height rootEvent root)) :
    rootEvent < done := by
  obtain ⟨y,c,id',root',before,after,mem,shape,hd,hi,ht,hh,he,hr⟩ :=
    visit_marker_index D tape C dec K v hv done id t height rootEvent root hit
  have pos : 0 < cellCount 18 := by
    change 0 < cellCount (17+1)
    simp only [cellCount]
    omega
  omega

#print axioms visit_marker_ordered
#print axioms shifted_marker_at
#print axioms visit_marker_index
end AspisRR.RoundSalt83
end
