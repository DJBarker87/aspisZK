import HonestCallProgrammedComposition

/-! Pure observer-code fold. Patches, read provenance, refusals and all event
marks are retained as local data. Only an unpatched read queries the base
oracle. This is execution factorization, not a law or security argument. -/
set_option autoImplicit false
namespace ManySpend.TraceFold
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]

def evalProgram (H : Q → A) : Program Q A R → R
  | .done r => r
  | .ask q next => evalProgram H (next (H q))

def prepend (j : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (z : PRun Public Request Publication Q A Ctx R) : PRun Public Request Publication Q A Ctx R :=
  ⟨z.result, j ++ z.journal, z.final⟩

def readJournal (s : OracleState Q A) (o : Origin) (q : Q) (a : A) :
    List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A) :=
  .inl (.read o q a) :: (match findPatch s.patches q with
    | some p => [.inr (.patchedRead o q p.2)]
    | none => [])

/-- A stateful programmed trace is an ordinary observer program returning its
complete receipt. The state is observer-maintained data, never a new oracle. -/
def fold : PTrace Public Request Publication Q A Ctx R → OracleState Q A →
    Program Q A (PRun Public Request Publication Q A Ctx R)
  | .done r, s => .done ⟨r, [], s⟩
  | .read o q next, s =>
      match findPatch s.patches q with
      | some p => (fold (next p.1) {s with reads := (q,o) :: s.reads}).bind
          (fun z => .done (prepend (readJournal s o q p.1) z))
      | none => .ask q fun a => (fold (next a) {s with reads := (q,o) :: s.reads}).bind
          (fun z => .done (prepend (readJournal s o q a) z))
  | .mark e next, s => (fold next s).bind (fun z => .done (prepend [.inl (.event e)] z))
  | .program owner points next, s =>
      let z := install owner points s
      (fold next z.1).bind (fun w => .done (prepend (z.2.map Sum.inr) w))

theorem evalProgram_bind {S : Type} (H : Q → A) (p : Program Q A R) (f : R → Program Q A S) :
    evalProgram H (p.bind f) = evalProgram H (f (evalProgram H p)) := by
  induction p with
  | done r => rfl
  | ask q next ih => exact ih (H q)

theorem fold_run (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s, evalProgram H (fold T s) = T.runFrom H s := by
  induction T with
  | done r => intro s; rfl
  | read o q next ih =>
    intro s
    cases hp : findPatch s.patches q with
    | none =>
      simp only [fold, hp, evalProgram, evalProgram_bind, ih, prepend,
        readJournal, PTrace.runFrom, effective, hp, List.nil_append, List.cons_append]
    | some p =>
      simp only [fold, hp, evalProgram_bind, evalProgram, ih, prepend,
        readJournal, PTrace.runFrom, effective, hp, List.cons_append, List.nil_append]
  | mark e next ih =>
    intro s
    simp only [fold, evalProgram_bind, evalProgram, ih, prepend, PTrace.runFrom,
      List.cons_append, List.nil_append]
  | program owner points next ih =>
    intro s
    simp only [fold, evalProgram_bind, evalProgram, ih, prepend, PTrace.runFrom]

/-- The fold transports arbitrary joint Seen tests, including every bottom or
withheld reply. No public event is projected away by the fold. -/
theorem fold_observation {S : Type} (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx (Bool × S)) (s : OracleState Q A) :
    pobservation (evalProgram H (fold T s)) = pobservation (T.runFrom H s) := by
  rw [fold_run]

end ManySpend.TraceFold
#print axioms ManySpend.TraceFold.evalProgram_bind
#print axioms ManySpend.TraceFold.fold_run
#print axioms ManySpend.TraceFold.fold_observation
