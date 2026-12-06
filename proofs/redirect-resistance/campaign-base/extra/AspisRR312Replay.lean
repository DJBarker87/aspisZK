import AspisRR285Replay
import AspisRRKSC2Origins

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round312
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RoundKSC2

/-- Consume prior reads by occurrence, preserving the origin of every live read. -/
def replayOrigin {O : Type} : List (Bytes × State) → OriginProgram O → OriginProgram O
  | [], p => p
  | _ :: _, .done o => .done o
  | (_, v) :: rest, .ask _ next => replayOrigin rest (next v)
  | (_, v) :: rest, .honest _ next => replayOrigin rest (next v)

theorem erase_replayOrigin {O : Type} (p : OriginProgram O) :
    ∀ L, eraseOrigin (replayOrigin L p) = Round285.replay L (eraseOrigin p) := by
  induction p with
  | done o => intro L; cases L <;> rfl
  | ask a next ih =>
      intro L
      cases L with
      | nil => rfl
      | cons q rest => cases q with | mk b v => exact ih v rest
  | honest a next ih =>
      intro L
      cases L with
      | nil => rfl
      | cons q rest => cases q with | mk b v => exact ih v rest

#print axioms erase_replayOrigin
end AspisRR.Round312
end
