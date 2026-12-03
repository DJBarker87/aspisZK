import HonestCallProgrammed

/-! A trace monitor charges only declared observable actions. Provider reads
and patch installation can be assigned zero, so hidden native work never
controls termination. This is a trace transformation, not yet a Campaign
realization or the full monitored hybrid comparison. -/
set_option autoImplicit false
namespace ManySpend.WorkMonitor
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R : Type}
variable (readWeight : Origin → Nat) (eventWeight : Event Public Request Publication Ctx → Nat)

def used : List (Entry Public Request Publication Q A Ctx) → Nat
  | [] => 0
  | .read o _ _ :: xs => readWeight o + used xs
  | .event e :: xs => eventWeight e + used xs

def monitor (fuel : Nat) : PTrace Public Request Publication Q A Ctx R →
    PTrace Public Request Publication Q A Ctx (Option R)
  | .done r => .done (some r)
  | .read o q next => if readWeight o ≤ fuel then
      .read o q (fun a => monitor (fuel - readWeight o) (next a)) else .done none
  | .mark e next => if eventWeight e ≤ fuel then
      .mark e (monitor (fuel - eventWeight e) next) else .done none
  | .program k points next => .program k points (monitor fuel next)

variable [DecidableEq Q]

 theorem used_read (H : Q → A) (o : Origin) (q : Q)
    (next : A → PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    used readWeight eventWeight (entries ((PTrace.read o q next).runFrom H s).journal) =
      readWeight o + used readWeight eventWeight
        (entries ((next (effective s.patches H q)).runFrom H {s with reads := (q,o)::s.reads}).journal) := by
  cases hp : findPatch s.patches q <;>
    simp only [PTrace.runFrom,hp,entries_inl,entries_append,entries_nil,entries_inr,List.nil_append,used]

 theorem used_program (H : Q → A) (k : Nat) (points : Patch Q A)
    (next : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    used readWeight eventWeight (entries ((PTrace.program k points next).runFrom H s).journal) =
      used readWeight eventWeight (entries (next.runFrom H (install k points s).1).journal) := by
  simp only [PTrace.runFrom,entries_append,entries_map_inr,List.nil_append]

/-- Exact result, full original/auxiliary journal and final oracle state on
every path whose observable action cost fits. No provider read bound is used. -/
theorem exact_run (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ fuel s, used readWeight eventWeight (entries (T.runFrom H s).journal) ≤ fuel →
      ((monitor readWeight eventWeight fuel T).runFrom H s) =
        ⟨some (T.runFrom H s).result,(T.runFrom H s).journal,(T.runFrom H s).final⟩ := by
  induction T with
  | done r => intros; rfl
  | read o q next ih =>
    intro fuel s bound
    rw [used_read] at bound
    have fits : readWeight o ≤ fuel := Nat.le_trans (Nat.le_add_right _ _) bound
    have tail := ih (effective s.patches H q) (fuel-readWeight o)
      {s with reads := (q,o)::s.reads} (by omega)
    simp only [monitor,if_pos fits,PTrace.runFrom]
    rw [tail]
  | mark e next ih =>
    intro fuel s bound
    change eventWeight e + used readWeight eventWeight (entries (next.runFrom H s).journal) ≤ fuel at bound
    have fits : eventWeight e ≤ fuel := Nat.le_trans (Nat.le_add_right _ _) bound
    have tail := ih (fuel-eventWeight e) s (by omega)
    simp only [monitor,if_pos fits,PTrace.runFrom]
    rw [tail]
  | program k points next ih =>
    intro fuel s bound
    rw [used_program] at bound
    have tail := ih fuel (install k points s).1 bound
    simp only [monitor,PTrace.runFrom]
    rw [tail]

/-- Every monitored path obeys the same observable budget, under any oracle,
initial programming state, schedule or selected coins. -/
theorem bounded_run (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ fuel s, used readWeight eventWeight
      (entries (((monitor readWeight eventWeight fuel T).runFrom H s).journal)) ≤ fuel := by
  induction T with
  | done r => intros; exact Nat.zero_le _
  | read o q next ih =>
    intro fuel s
    by_cases fits : readWeight o ≤ fuel
    · rw [monitor,if_pos fits,used_read]
      have tail := ih (effective s.patches H q) (fuel-readWeight o) {s with reads := (q,o)::s.reads}
      omega
    · simp only [monitor,if_neg fits,PTrace.runFrom,entries_nil,used]
      exact Nat.zero_le _
  | mark e next ih =>
    intro fuel s
    by_cases fits : eventWeight e ≤ fuel
    · simp only [monitor,if_pos fits,PTrace.runFrom,entries_inl,used]
      have tail := ih (fuel-eventWeight e) s
      omega
    · simp only [monitor,if_neg fits,PTrace.runFrom,entries_nil,used]
      exact Nat.zero_le _
  | program k points next ih =>
    intro fuel s
    rw [monitor,used_program]
    exact ih fuel (install k points s).1

end ManySpend.WorkMonitor
#print axioms ManySpend.WorkMonitor.exact_run
#print axioms ManySpend.WorkMonitor.bounded_run
