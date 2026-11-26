import AspisRR312Replay

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round313
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RoundKSC2 AspisRR.Round312

/-- A complete evaluated trace consumes every marked read during replay. -/
theorem replayOrigin_complete {O : Type} (H : Bytes → State) (p : OriginProgram O) :
    replayOrigin ((originEval H p).1.map Prod.snd) p = .done (originEval H p).2 := by
  induction p with
  | done o => rfl
  | ask a next ih =>
      simp only [originEval, List.map_cons, replayOrigin]
      exact ih (H a)
  | honest a next ih =>
      simp only [originEval, List.map_cons, replayOrigin]
      exact ih (H a)

#print axioms replayOrigin_complete
end AspisRR.Round313
end
