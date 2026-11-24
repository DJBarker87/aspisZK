import AspisRRSalt69Rooted
import AspisRRSalt65Install

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt70
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt64 AspisRR.RoundSalt65 AspisRR.RoundSalt69

/-- The stage lists computed by the complete oracle along the instrumented call. -/
def stageLists (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height : Nat) : Nat → Yc → List (List SEvent)
  | 0, _ => []
  | k+1, y =>
      let mid := eval K (Round87.capture (midC D h.replies.length y))
      let tree := eval K (program nodeC (addrC D tape h h.replies.length y mid.2.2) height 0)
      let id := stageId h.replies.length y
      completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape h h.replies.length y mid.2.2 id tree.2 K) K height ::
      stageLists D tape h K height k (updC y mid.2 (tree.1, tree.2))

theorem instrumented_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) (es : List SEvent) :
    (eval K (instrumented nodeC D tape x h height k y es)).2.2 =
      es ++ (stageLists D tape h K height k y).flatten := by
  induction k generalizing y es with
  | zero => simp [instrumented, stageLists, eval_bind, eval]
  | succ k ih =>
    simp only [instrumented, eval_bind, Round87.capture_eval]
    rw [rooted_stage_eval D tape h h.replies.length y (eval K (midC D h.replies.length y)).2
      (stageId h.replies.length y) K height x]
    simp only [ih, stageLists, Round87.capture_eval, List.flatten_cons, List.append_assoc]

#print axioms instrumented_events
end AspisRR.RoundSalt70
end
