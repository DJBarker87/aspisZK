import ProgramFuel
import ProgrammedCampaignSplice

/-! The ordinary observer fold queries the base oracle no more often than
the full trace reads it. This applies to every oracle state and hybrid. -/
set_option autoImplicit false
namespace ManySpend.FiniteTree
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
variable {Public Request Publication Q A Ctx R S : Type} [DecidableEq Q]

def readCount : List (Entry Public Request Publication Q A Ctx) → Nat
  | [] => 0
  | .read _ _ _ :: xs => 1 + readCount xs
  | .event _ :: xs => readCount xs

theorem readCount_eq (log : List (Entry Public Request Publication Q A Ctx)) :
    readCount log = readsFrom log (fun _ => true) := by
  induction log with
  | nil => rfl
  | cons e es ih => cases e <;> simpa [readCount,readsFrom,Nat.add_comm] using ih

theorem queries_map (H : Q → A) (p : Program Q A R) (f : R → S) :
    queries H (p.bind (fun r => .done (f r))) = queries H p := by
  induction p with
  | done r => rfl
  | ask q next ih => exact congrArg (fun n => 1+n) (ih (H q))

theorem fold_queries_le (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s, queries H (fold T s) ≤ readCount (entries (T.runFrom H s).journal) := by
  induction T with
  | done r => intro s; exact Nat.le_refl 0
  | read o q next ih =>
    intro s
    cases hp : findPatch s.patches q with
    | none =>
      have h := ih (H q) {s with reads := (q,o)::s.reads}
      simpa only [fold,hp,queries,queries_map,PTrace.runFrom,effective,hp,
        entries_inl,entries_append,entries_nil,List.nil_append,readCount] using Nat.add_le_add_left h 1
    | some p =>
      have h := ih p.1 {s with reads := (q,o)::s.reads}
      simp only [fold,hp,queries_map,PTrace.runFrom,effective,hp,entries_inl,
        entries_append,entries_inr,entries_nil,List.nil_append,readCount]
      omega
  | mark e next ih =>
    intro s
    simpa only [fold,queries_map,PTrace.runFrom,entries_inl,readCount] using ih s
  | program i p next ih =>
    intro s
    simpa only [fold,queries_map,PTrace.runFrom,entries_append,entries_map_inr,List.nil_append]
      using ih (install i p s).1

/-- Fixed finite-carrier encoding of the ACTUAL observer-maintained fold.
The sole budget premise is on this reached trace, not all Program branches. -/
theorem capped_fold_exact (D : Finset Q) (outside H : Q → A)
    (agree : ∀ q, q ∉ D → outside q = H q) (n : Nat)
    (T : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A)
    (budget : readsFrom (entries (T.runFrom H s).journal) (fun _ => true) ≤ n) :
    PTOP.PrivacyGame.Chain.real (cappedTree D outside n (fold T s)) (fun q => H q.val) =
      some (T.runFrom H s) := by
  rw [cappedTree_exact D outside H agree n (fold T s) ?_,fold_run]
  exact (fold_queries_le H T s).trans (by rw [readCount_eq]; exact budget)

end ManySpend.FiniteTree
#print axioms ManySpend.FiniteTree.readCount_eq
#print axioms ManySpend.FiniteTree.queries_map
#print axioms ManySpend.FiniteTree.fold_queries_le
#print axioms ManySpend.FiniteTree.capped_fold_exact
