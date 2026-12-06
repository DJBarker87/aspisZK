import AspisRRSalt26Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt27
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational

/-- An abstract sequence of stateful oracle stages, accumulating their saves. -/
def collect {Y Stage Event : Type} (step : Y → Program Bytes State (Y × Stage))
    (events : Stage → List Event) : Nat → Y → List Event → Program Bytes State (List Event)
  | 0, _, es => .done es
  | k + 1, y, es => bind (step y) fun r => collect step events k r.1 (es ++ events r.2)

/-- The stage list traced by evaluating the same steps against an oracle. -/
def stages {Y Stage : Type} (step : Y → Program Bytes State (Y × Stage))
    (K : Bytes → State) : Nat → Y → List Stage
  | 0, _ => []
  | k + 1, y => let r := (eval K (step y)).2
                r.2 :: stages step K k r.1

/-- Evaluation accumulates exactly the saves belonging to the executed stages. -/
theorem collect_events {Y Stage Event : Type} (step : Y → Program Bytes State (Y × Stage))
    (events : Stage → List Event) (K : Bytes → State) :
    ∀ (k : Nat) (y : Y) (es : List Event),
      (eval K (collect step events k y es)).2 = es ++ (stages step K k y).flatMap events := by
  intro k
  induction k with
  | zero => intro y es; simp only [collect, eval, stages, List.flatMap_nil, List.append_nil]
  | succ k ih =>
    intro y es
    simp only [collect, eval_bind, stages, List.flatMap_cons]
    rw [ih, List.append_assoc]

#print axioms collect_events
end AspisRR.RoundSalt27
end
