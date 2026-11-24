import AspisRRSalt28Abstract
import AspisRR201Run

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt28
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational

/-- The same stages, without event collection. -/
def plain {Y Stage O : Type} (step : Y → Program Bytes State (Y × Stage))
    (finish : Y → Program Bytes State O) : Nat → Y → Program Bytes State O
  | 0, y => finish y
  | k + 1, y => bind (step y) fun r => plain step finish k r.1

/-- Collecting events leaves any final observation that ignores them unchanged. -/
theorem execute_observation {Y Stage Event O R : Type}
    (step : Y → Program Bytes State (Y × Stage)) (events : Stage → List Event)
    (finish : Y → Program Bytes State O) (observe : O → R) :
    ∀ (k : Nat) (y : Y) (es : List Event),
      bind (execute step events k y es) (fun r => bind (finish r.1) (fun o => .done (observe o))) =
      bind (plain step finish k y) (fun o => .done (observe o)) := by
  intro k
  induction k with
  | zero => intro y es; rfl
  | succ k ih =>
    intro y es
    simp only [execute, plain, AspisRR.Round201.bind_assoc']
    apply congrArg (bind (step y))
    funext r
    exact ih _ _

#print axioms execute_observation
end AspisRR.RoundSalt28
end
