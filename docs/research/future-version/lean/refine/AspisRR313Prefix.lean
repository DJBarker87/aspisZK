import AspisRR313Replay

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round313
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RoundKSC2 AspisRR.Round312

/-- Replay consumes the whole evaluated prefix and leaves its continuation. -/
theorem replayOrigin_bind_prefix {O R : Type} (H : Bytes → State)
    (p : OriginProgram O) (next : O → OriginProgram R) :
    replayOrigin ((originEval H p).1.map Prod.snd) (bindOrigin p next) =
      next (originEval H p).2 := by
  induction p with
  | done o => rfl
  | ask a tail ih =>
      simp only [originEval, List.map_cons, bindOrigin, replayOrigin]
      exact ih (H a)
  | honest a tail ih =>
      simp only [originEval, List.map_cons, bindOrigin, replayOrigin]
      exact ih (H a)

#print axioms replayOrigin_bind_prefix
end AspisRR.Round313
end
