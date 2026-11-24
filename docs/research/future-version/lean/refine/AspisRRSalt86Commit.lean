import AspisRRSalt85Occurrence

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt86
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt85

/-- A generated commit uses one of the stage's supplied leaves. -/
theorem events_commit_leaf (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height i off : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : SEvent.commit t l v p c o ∈ events node family id leaf K height i off) :
    ∃ j, l = leaf j := by
  induction height generalizing i off with
  | zero =>
    simp only [events, List.mem_singleton, SEvent.commit.injEq] at hit
    exact ⟨i, hit.2.1⟩
  | succ height ih =>
    simp only [events, List.mem_append, List.mem_singleton] at hit
    rcases hit with (hit | hit) | hit
    · exact ih (2*i) off hit
    · exact ih (2*i+1) (off + Round89.cellCount height) hit
    · cases hit

/-- An observed stage commit carries the identifier of that stage. -/
theorem stageEntry_commit_id (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height : Nat) (y : Yc)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : SEvent.commit t l v p c o ∈ stageEntry D tape h K height y) :
    l.instanceId = stageId h.replies.length y := by
  simp only [stageEntry, completed, List.mem_append, List.mem_singleton] at hit
  rcases hit with hit | hit
  · obtain ⟨j, hj⟩ := events_commit_leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit
    rw [hj]
    rfl
  · cases hit

/-- A commit and marker with the same identifier occur in the same stage. -/
theorem commit_marker_stage_unique (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height i j : Nat) (y : Yc)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (family : Tree) (n rootEvent : Nat) (root : State)
    (hc : SEvent.commit t l v p c o ∈
      stageEntry D tape h K height (stageState D tape h K height i y))
    (hm : SEvent.treeBuilt l.instanceId family n rootEvent root ∈
      stageEntry D tape h K height (stageState D tape h K height j y)) : i = j := by
  apply stageState_id_unique D tape h K height i j y
  exact (stageEntry_commit_id D tape h K height _ t l v p c o hc).symm.trans
    (stageEntry_marker_id D tape h K height _ l.instanceId family n rootEvent root hm)

#print axioms events_commit_leaf
#print axioms stageEntry_commit_id
#print axioms commit_marker_stage_unique
end AspisRR.RoundSalt86
end
