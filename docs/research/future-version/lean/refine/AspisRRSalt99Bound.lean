import AspisRRSalt98Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt99
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- A saved leaf and both bounds refer to the same actual visit stage. -/
theorem saved_stage_joint_bounds {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (y : Yc) (mid root : State) (i : Nat),
      completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D tape v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K) K 18 ∈ RoundSalt82.visitStages D tape K v ∧
      l = stageLeaf D tape v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K i ∧
      i < 2^18 ∧ y.s < 3 * nAttempts D tape v.history ∧ y.s < 24 := by
  obtain ⟨value,p,c,o,mem⟩ := saved
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have atEvents : (appendShifted [] (RoundSalt82.visitStages D tape K v))[j]? =
      some (.commit t l value p c o) := by
    rw [← RoundSalt82.visit_events D tape C dec K v hv]; exact hit
  obtain ⟨stage, smem, before, after, shape, lo, hi, localhit⟩ :=
    RoundSalt83.indexed_stage [] (RoundSalt82.visitStages D tape K v) j _ (by simp) atEvents
  obtain ⟨y,mid,root,eq,hb,h24⟩ := RoundSalt98.visit_stage_bounded D tape K v stage smem
  subst stage
  have member := RoundSalt88.shifted_commit_in_build nodeC (famT (stageFamily y))
    (stageId v.history.replies.length y)
    (stageLeaf D tape v.history v.history.replies.length y mid
      (stageId v.history.replies.length y) root K) K 18 before.length
    (j-before.length) t l value p c o localhit
  obtain ⟨i,eq,lower,upper⟩ := RoundSalt98.build_leaf_bounded nodeC
    (stageLeaf D tape v.history v.history.replies.length y mid
      (stageId v.history.replies.length y) root K) K 18 0 before.length
    (before.length + (j-before.length)) l member
  exact ⟨y,mid,root,i,smem,eq,by simpa using upper,hb,h24⟩

#print axioms saved_stage_joint_bounds
end AspisRR.RoundSalt99
end
