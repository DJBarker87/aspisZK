import ProgrammedWorkMonitor

/-! The monitor uses the interface's unchanged work metric. Honest calls,
including withheld or denied calls, and submissions cost one unit each;
requester and own-prover reads cost one each. Verifier/provider reads are
uncharged here and require their own envelopes for total oracle-query bounds. -/
set_option autoImplicit false
namespace ManySpend.WorkMonitor
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R : Type}

def observerRead : Origin → Bool
  | .requester | .ownProver _ => true
  | _ => false

def readCost (o : Origin) : Nat := if observerRead o then 1 else 0

def eventCost : Event Public Request Publication Ctx → Nat
  | .request _ _ _ | .submitted _ _ _ => 1
  | _ => 0

def eventCount (test : Event Public Request Publication Ctx → Bool) :
    List (Entry Public Request Publication Q A Ctx) → Nat
  | [] => 0
  | .read _ _ _ :: xs => eventCount test xs
  | .event e :: xs => (if test e then 1 else 0) + eventCount test xs

 theorem count_positions (test : Event Public Request Publication Ctx → Bool)
    (log : List (Entry Public Request Publication Q A Ctx)) :
    eventCount test log = (positions log test).length := by
  have aux : ∀ (xs : List (Entry Public Request Publication Q A Ctx)) (idx : Nat),
      (xs.zipIdx idx |>.filterMap (fun z => match z.1 with
        | .read _ _ _ => none
        | .event e => if test e then some z.2 else none)).length = eventCount test xs := by
    intro xs
    induction xs with
    | nil => intro idx; rfl
    | cons e xs ih =>
      intro idx
      cases e with
      | read o q a => simpa only [List.zipIdx_cons,List.filterMap_cons,eventCount] using ih (idx+1)
      | event e =>
        cases h : test e <;> simp [List.zipIdx_cons,h,eventCount,ih,Nat.add_comm]
  exact (aux log 0).symm

/-- Exact equality with the three quantities in Budgeted; no new work unit. -/
theorem used_metric (log : List (Entry Public Request Publication Q A Ctx)) :
    used readCost eventCost log = readsFrom log observerRead +
      (positions log (fun | .submitted _ _ _ => true | _ => false)).length +
      (positions log (fun | .request _ _ _ => true | _ => false)).length := by
  rw [← count_positions,← count_positions]
  induction log with
  | nil => rfl
  | cons e log ih =>
    cases e with
    | read o q a =>
      cases o <;> simp [used,readCost,observerRead,readsFrom,eventCount] at ih ⊢ <;> omega
    | event e =>
      cases e <;> simp [used,eventCost,readsFrom,eventCount] at ih ⊢ <;> omega

 theorem budgeted_used (b : Budget) (log : List (Entry Public Request Publication Q A Ctx))
    (budget : Budgeted b log) : used readCost eventCost log ≤ b.total := by
  rw [used_metric,b.total_eq]
  exact Nat.add_le_add (Nat.add_le_add budget.1 budget.2.1) budget.2.2

variable [DecidableEq Q]

/-- Both endpoint identities use this exact theorem on their own Budgeted log.
The monitor preserves the complete journal and state, not merely the final bit. -/
theorem budgeted_exact (b : Budget) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A)
    (budget : Budgeted b (entries (T.runFrom H s).journal)) :
    ((monitor readCost eventCost b.total T).runFrom H s) =
      ⟨some (T.runFrom H s).result,(T.runFrom H s).journal,(T.runFrom H s).final⟩ :=
  exact_run readCost eventCost H T b.total s (budgeted_used b _ budget)

/-- Intermediate schedules need no endpoint-budget transfer: the transformed
trace obeys the observable cap on every table and every answer branch. -/
theorem monitored_metric (W : Nat) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    let log := entries (((monitor readCost eventCost W T).runFrom H s).journal)
    readsFrom log observerRead +
      (positions log (fun | .submitted _ _ _ => true | _ => false)).length +
      (positions log (fun | .request _ _ _ => true | _ => false)).length ≤ W := by
  intro log
  have h := used_metric (Public := Public) (Request := Request) (Publication := Publication)
    (Q := Q) (A := A) (Ctx := Ctx) log
  exact (le_of_eq h.symm).trans (bounded_run readCost eventCost H T W s)

end ManySpend.WorkMonitor
#print axioms ManySpend.WorkMonitor.count_positions
#print axioms ManySpend.WorkMonitor.used_metric
#print axioms ManySpend.WorkMonitor.budgeted_used
#print axioms ManySpend.WorkMonitor.budgeted_exact
#print axioms ManySpend.WorkMonitor.monitored_metric
