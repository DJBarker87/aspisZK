import AspisRRSalt84StageId
import AspisRRSalt70Chain

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt84
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70

/-- Each stage entry carries the ID of a counter in the traversed interval. -/
theorem stage_list_indexed (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height k : Nat) (y : Yc) (es : List SEvent)
    (mem : es ∈ stageLists D tape h K height k y) :
    ∃ (z : Yc) (c root : State),
      es = completed nodeC (famT (stageFamily z)) (stageId h.replies.length z)
        (stageLeaf D tape h h.replies.length z c (stageId h.replies.length z) root K) K height ∧
      y.s ≤ z.s ∧ z.s < y.s + k := by
  induction k generalizing y with
  | zero => simp [stageLists] at mem
  | succ k ih =>
    simp only [stageLists, List.mem_cons] at mem
    rcases mem with he | he
    · exact ⟨y, _, _, he, by omega, by omega⟩
    · obtain ⟨z,c,root,eq,lo,hi⟩ := ih _ he
      simp only [updC] at lo hi
      exact ⟨z,c,root,eq, by omega, by omega⟩

#print axioms stage_list_indexed
end AspisRR.RoundSalt84
end
