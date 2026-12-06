import RplB2cRun

/-! The receipt sequence is the actual programmed interpreter's read sequence.
Prior patches are retained, so the oracle here is effective s.patches H. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.Rpl.B2c
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
variable {Public Request Publication Ctx : Type}

/-- Keep all read/answer occurrences, including reads served by prior patches. -/
def readPairs : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State) → List (Bytes × State)
  | [] => []
  | .inl (.read _ a v) :: rest => (a,v) :: readPairs rest
  | _ :: rest => readPairs rest

theorem readPairs_append (xs ys : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)) :
    readPairs (xs ++ ys) = readPairs xs ++ readPairs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x with
    | inl x => cases x <;> simp only [List.cons_append,readPairs,ih]
    | inr x => simp only [List.cons_append,readPairs,ih]

theorem readTasks_trace (H : Bytes → State) (o : Origin) (tasks : List Task) (before : TreeReader)
    (s : OracleState Bytes State) :
    let z := (@plift Public Request Publication Bytes State Ctx TreeReader o (readTasks tasks before)).runFrom H s
    let receipts := execute (effective s.patches H) tasks before
    z.result = receipts.1 ∧ readPairs z.journal = receipts.2.map Prod.snd ∧ z.final.patches = s.patches := by
  induction tasks generalizing before s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a rest ih =>
    have step := ih (setLabel before a.target (effective s.patches H (a.address before)))
      {s with reads := (a.address before,o) :: s.reads}
    dsimp only at step
    dsimp only [readTasks,plift,lift,embed,PTrace.runFrom]
    refine ⟨step.1,?_,step.2.2⟩
    cases hp : findPatch s.patches (a.address before) with
    | none => simpa only [hp,List.nil_append,readPairs,execute,List.map_cons,plift] using (congrArg
        (List.cons (a.address before,effective s.patches H (a.address before))) step.2.1)
    | some p => simpa only [hp,List.cons_append,List.nil_append,readPairs,execute,List.map_cons,plift] using (congrArg
        (List.cons (a.address before,effective s.patches H (a.address before))) step.2.1)

#print axioms readPairs_append
#print axioms readTasks_trace
end ManySpend.Rpl.B2c
