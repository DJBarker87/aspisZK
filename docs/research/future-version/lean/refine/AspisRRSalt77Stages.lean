import AspisRRSalt77Marker

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt77
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- Every stage list entry has the campaign's completed-stage form. -/
theorem stage_list_shape (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height k : Nat) (y : Yc) (es : List SEvent)
    (mem : es ∈ stageLists D tape h K height k y) :
    ∃ (y' : Yc) (c : State) (id : CommitmentId) (root : State),
      es = completed nodeC (famT (stageFamily y')) id
        (stageLeaf D tape h h.replies.length y' c id root K) K height := by
  induction k generalizing y with
  | zero => simp [stageLists] at mem
  | succ k ih =>
    simp only [stageLists, List.mem_cons] at mem
    rcases mem with he | he
    · exact ⟨y, _, _, _, he⟩
    · exact ih _ he

#print axioms stage_list_shape
end AspisRR.RoundSalt77
end
