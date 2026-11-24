import AspisRRSalt74Offset

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt74
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt64 AspisRR.RoundSalt65 AspisRR.RoundSalt69
open AspisRR.RoundSalt70

def appendShifted : List SEvent → List (List SEvent) → List SEvent
  | es, [] => es
  | es, stage :: rest => appendShifted (es ++ stage.map (shiftEvent es.length)) rest

theorem instrumented_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) (es : List SEvent) :
    (eval K (instrumented nodeC D tape x h height k y es)).2.2 =
      appendShifted es (stageLists D tape h K height k y) := by
  induction k generalizing y es with
  | zero => simp [instrumented, stageLists, appendShifted, eval_bind, eval]
  | succ k ih =>
    simp only [instrumented, eval_bind, Round87.capture_eval]
    rw [rooted_stage_eval D tape h h.replies.length y (eval K (midC D h.replies.length y)).2
      (stageId h.replies.length y) K height x]
    simp only [ih, stageLists, Round87.capture_eval, appendShifted]

theorem installed_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) :
    (eval K (installedCall nodeC D tape x h height k y)).2.privateRun.events =
      appendShifted [] (stageLists D tape h K height k y) := by
  simp only [installedCall, eval_bind, eval, List.append_nil]
  exact instrumented_events D tape x h K height k y []

#print axioms instrumented_events
#print axioms installed_events
end AspisRR.RoundSalt74
end
