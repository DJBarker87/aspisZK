import AspisRRSalt27Chain

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt28
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational

/-- Execute stages, retaining the final state and their accumulated events. -/
def execute {Y Stage Event : Type} (step : Y → Program Bytes State (Y × Stage))
    (events : Stage → List Event) : Nat → Y → List Event → Program Bytes State (Y × List Event)
  | 0, y, es => .done (y, es)
  | k + 1, y, es => bind (step y) fun r => execute step events k r.1 (es ++ events r.2)

/-- The saved events are exactly those of the evaluated stages. -/
theorem execute_events {Y Stage Event : Type} (step : Y → Program Bytes State (Y × Stage))
    (events : Stage → List Event) (K : Bytes → State) :
    ∀ (k : Nat) (y : Y) (es : List Event),
      (eval K (execute step events k y es)).2.2 =
        es ++ (RoundSalt27.stages step K k y).flatMap events := by
  intro k
  induction k with
  | zero => intro y es; simp only [execute, eval, RoundSalt27.stages, List.flatMap_nil, List.append_nil]
  | succ k ih =>
    intro y es
    simp only [execute, eval_bind, RoundSalt27.stages, List.flatMap_cons]
    rw [ih, List.append_assoc]

#print axioms execute_events
end AspisRR.RoundSalt28
end
