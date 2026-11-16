import AspisDigScheduleRun
import AspisDigAdequacy

/-! Call-count accounting for finite digest syntax and the explicit transcript
schedule. A source value equation does not transport this cost. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CallCount
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

/-- Counts issued requests, including duplicates, independently of acceptance. -/
def count {A : Type} (H : Oracle) (p : Program Bytes State A) : Nat :=
  (eval H p).1.length

theorem count_bind {A B : Type} (H : Oracle) (p : Program Bytes State A)
    (f : A → Program Bytes State B) :
    count H (bind p f) = count H p + count H (f (eval H p).2) := by
  simp only [count, eval_bind, List.length_append]

/-- Failure and abort constructors have zero further cost. -/
theorem terminal_counts {A : Type} (H : Oracle) (a : A) (e : Error) :
    (DigCode.trace H (.done a)).length = 0 ∧
    (DigCode.trace H (.fail e : DigCode A)).length = 0 ∧
    (DigCode.trace H (.div : DigCode A)).length = 0 := by
  exact ⟨rfl,rfl,rfl⟩

/-- A uniform syntactic budget retains every reply branch. -/
def Within {A : Type} : Nat → DigCode A → Prop
  | _, .done _ => True
  | _, .fail _ => True
  | _, .div => True
  | 0, .call _ _ => False
  | n+1, .call _ next => ∀ b, Within n (next b)

theorem within_trace {A : Type} (n : Nat) (p : DigCode A) (hp : Within n p)
    (H : Oracle) : (DigCode.trace H p).length ≤ n := by
  induction p generalizing n with
  | done a => simp [DigCode.trace, DigCode.program, eval]
  | fail e => simp [DigCode.trace, DigCode.program, eval]
  | div => simp [DigCode.trace, DigCode.program, eval]
  | call ps next ih =>
    cases n with
    | zero => exact False.elim hp
    | succ n =>
      rw [DigCode.trace_call, List.length_cons]
      exact Nat.succ_le_succ (ih _ n (hp _))

/-- Repeating an identical stateless digest is invisible to Result values. -/
def repeatCall (ps : Parts) : Nat → DigCode Unit
  | 0 => .done ()
  | n+1 => .call ps (fun _ => repeatCall ps n)

theorem repeat_value (ps : Parts) (n : Nat) (D : aspis_core.digest.Digest32 Unit) :
    DigCode.run D (repeatCall ps (n+1)) = DigCode.run D (DigCode.once ps) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [repeatCall, DigCode.run] at ih ⊢
    rw [ih]
    exact (DigCode.once_twice_run ps D).symm

theorem repeat_count (ps : Parts) (n : Nat) (H : Oracle) :
    (DigCode.trace H (repeatCall ps n)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [repeatCall, DigCode.trace_call, List.length_cons] using congrArg Nat.succ ih

/-- Hence even universal instance value equality supplies no finite cost bound
for all reifications of the same function. No successful-run premise fixes it. -/
theorem no_value_cost_bound (ps : Parts) (N : Nat) (H : Oracle) :
    ∃ p : DigCode Unit,
      (∀ D, DigCode.run D p = DigCode.run D (DigCode.once ps)) ∧
      N < (DigCode.trace H p).length := by
  exact ⟨repeatCall ps (N+1), repeat_value ps N, by rw [repeat_count]; omega⟩

def rowBudget (i : Nat) : Nat :=
  if i = 0 then 4 else if i = 26 then 4 else if i = 31 then 17 else 3

def rowsBudget : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i => rowBudget i + rowsBudget k (i+1)

theorem pairs_count (H : Oracle) (out : List State → List State → Operations.C)
    (k : Nat) (s : State) (bs xs : List State) :
    count H (Operations.pairs out k s bs xs) = 2*k := by
  induction k generalizing s bs xs with
  | zero => rfl
  | succ k ih =>
    simp only [Operations.pairs, count, eval, List.length_cons]
    change count H (Operations.pairs out k _ _ _) + 1 + 1 = _
    rw [ih]
    omega

theorem row_count (H : Oracle) (i : Nat) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) : count H (Operations.row i P m) ≤ rowBudget i := by
  cases i with
  | zero =>
    cases he : LiteralTranscript.erase m <;>
      simp [Operations.row, Operations.plain, he, count, eval, rowBudget]
  | succ j =>
    cases he : LiteralTranscript.erase m with
    | initial root =>
      simp only [Operations.row, he, count, eval, List.length_cons, List.length_nil]
      unfold rowBudget
      split <;> (try split) <;> (try split) <;> omega
    | payload message =>
      by_cases h26 : j+1 = 26
      · simp [Operations.row, he, h26, count, eval, rowBudget]
      · by_cases h31 : j+1 = 31
        · simp only [Operations.row, he, ite_eq_right h26, ite_eq_left h31, count, eval,
            List.length_cons]
          change count H (Operations.pairs _ 8 _ [] []) + 1 ≤ _
          rw [pairs_count]
          simp [rowBudget, h31]
        · simp [Operations.row, Operations.plain, he, h26, h31, count, eval, rowBudget]

theorem rows_count (H : Oracle) (pr : AspisR33.ProtocolR33) (stored : Bytes)
    (pf : LiteralByteProtocol.Proof) (k i : Nat) (P : LiteralTranscript.Prefix) :
    count H (Operations.run pr stored pf k i P) ≤ rowsBudget k i := by
  induction k generalizing i P with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [Operations.run, count_bind]
    exact Nat.add_le_add (row_count H i P _) (ih (i+1) _)

theorem rowsBudget40 : rowsBudget 40 0 = 136 := by decide

theorem schedule40_count (H : Oracle) (pr : AspisR33.ProtocolR33) (stored : Bytes)
    (pf : LiteralByteProtocol.Proof) (P : LiteralTranscript.Prefix) :
    count H (Operations.run pr stored pf 40 0 P) ≤ 136 := by
  simpa only [rowsBudget40] using rows_count H pr stored pf 40 0 P

#print axioms count_bind
#print axioms terminal_counts
#print axioms within_trace
#print axioms repeat_value
#print axioms repeat_count
#print axioms no_value_cost_bound
#print axioms pairs_count
#print axioms row_count
#print axioms rows_count
#print axioms rowsBudget40
#print axioms schedule40_count
end AspisRefine.CallCount
