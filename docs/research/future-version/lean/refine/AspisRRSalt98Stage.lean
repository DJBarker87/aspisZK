import AspisRRSalt98Bound

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt98
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- Every actual visit stage has a stage counter below the attempt census. -/
theorem visit_stage_bounded (D : R3Data) (tape : RTape) (K : Bytes → State)
    (v : Invocation SRun) (es : List SEvent)
    (mem : es ∈ RoundSalt82.visitStages D tape K v) :
    ∃ (y : Yc) (mid root : State),
      es = completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D tape v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K) K 18 ∧
      y.s < 3 * nAttempts D tape v.history ∧ y.s < 24 := by
  change es ∈ stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0,0,0,[]⟩ at mem
  obtain ⟨y,mid,root,eq,lo,hi⟩ := RoundSalt84.stage_list_indexed D tape v.history K 18
    (3 * nAttempts D tape v.history) ⟨0,0,0,[]⟩ es mem
  have hb : y.s < 3 * nAttempts D tape v.history := by simpa using hi
  have hn := nAttempts_le D tape v.history
  exact ⟨y,mid,root,eq,hb,by omega⟩

#print axioms visit_stage_bounded
end AspisRR.RoundSalt98
end
