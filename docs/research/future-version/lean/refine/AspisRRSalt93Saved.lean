import AspisRRSalt92Clause
import AspisRRSalt89Coverage
import AspisRRSalt90Marker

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
open AspisRR.Round89 (cellCount)

attribute [local irreducible] RoundSalt82.visitStages stageLists completed stageLeaf appendShifted

/-- Every saved leaf has a matching completed marker in its visit. -/
theorem saved_marker {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ done height event, v.call.privateRun.eventAt done =
      some (.treeBuilt l.instanceId t height event l.root) := by
  obtain ⟨value,p,c,o,mem⟩ := saved
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have atEvents : (appendShifted [] (RoundSalt82.visitStages D tape K v))[j]? =
      some (.commit t l value p c o) := by
    rw [← RoundSalt82.visit_events D tape C dec K v hv]; exact hit
  obtain ⟨stage, smem, before, after, shape, lo, hi, localhit⟩ :=
    RoundSalt83.indexed_stage [] (RoundSalt82.visitStages D tape K v) j _ (by simp) atEvents
  have mem' := smem
  unfold RoundSalt82.visitStages at mem'
  obtain ⟨y,mid,id,root,eq,rooted⟩ := RoundSalt79.stage_list_rooted D tape v.history K
    v.publicInput 18 _ _ stage mem'
  subst stage
  let leaf := stageLeaf D tape v.history v.history.replies.length y mid id root K
  let b := RoundSalt47.build nodeC leaf K 18 0 before.length
  have member : (j,l) ∈ b.leaves := by
    have h := RoundSalt88.shifted_commit_in_build nodeC (famT (stageFamily y)) id leaf K 18
      before.length (j-before.length) t l value p c o localhit
    simpa only [Nat.add_sub_of_le lo] using h
  have hevents : v.call.privateRun.events = before ++
      (completed nodeC (famT (stageFamily y)) id leaf K 18).map (shiftEvent before.length) ++ after := by
    rw [RoundSalt82.visit_events D tape C dec K v hv]; exact shape
  have good : valid nodeC v.publicInput v.history v.call.privateRun id (famT (stageFamily y)) root 0 b := by
    apply RoundSalt74.embedded_shifted_valid nodeC (famT (stageFamily y)) id root leaf K
      v.publicInput v.history v.call.privateRun
    · exact stage_leaf_metadata D tape v.history _ y mid id root K
    · exact RoundSalt75.visit_received D tape C dec K v hv
    · exact hevents
  obtain ⟨li,lr,v',p',c',o',hit',_⟩ :=
    RoundSalt54.covered_leaf_receipt nodeC v.publicInput v.history v.call.privateRun id
      (famT (stageFamily y)) root b 0 j l good member
  change v.call.privateRun.eventAt j = some (.commit t l value p c o) at hit
  have teq : t = famT (stageFamily y) := by rw [hit] at hit'; cases hit'; rfl
  subst t
  subst id
  subst root
  refine ⟨before.length + cellCount 18, 18, before.length + (cellCount 18 - 1), ?_⟩
  rw [SRun.eventAt, hevents, RoundSalt74.completed_shift]
  simp only [List.append_assoc, List.getElem?_append, List.length_append, events_length]
  simp
  exact rooted

#print axioms saved_marker
end AspisRR.RoundSalt93
end
