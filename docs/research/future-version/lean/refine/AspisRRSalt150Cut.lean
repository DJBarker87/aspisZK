import AspisRRSalt149Average

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4

/-- Execute exactly the preceding adversary reads. Return the next input as
proof-only output data, before asking it; termination returns the empty input. -/
def beforeRead (base : Input) : Nat → Program Bytes State Input → Program Bytes State Input
  | _, .done _ => .done {base with stored := []}
  | 0, .ask a _ => .done {base with stored := a}
  | q+1, .ask a next => .ask a (fun x => beforeRead base q (next x))

/-- Exact cut equation, including repeats, early termination and adaptive
continuations. No honest read enters this prefix count. -/
theorem before_read_eval (base : Input) (H : Bytes → State) :
    ∀ q (p : Program Bytes State Input),
    eval H (beforeRead base q p) =
      ((eval H p).1.take q,
        {base with stored := ((eval H p).1[q]?).map Prod.fst |>.getD []}) := by
  intro q
  induction q with
  | zero =>
    intro p
    cases p <;> simp only [beforeRead, eval, List.take_zero,
      List.getElem?_nil, List.getElem?_cons_zero, Option.map_none,
      Option.map_some, Option.getD_none, Option.getD_some]
  | succ q ih =>
    intro p
    cases p with
    | done o => simp [beforeRead, eval]
    | ask a next =>
      simp only [beforeRead, eval, ih, List.take_succ_cons, List.getElem?_cons_succ]

#print axioms before_read_eval
end AspisRR.RoundSalt150
end
