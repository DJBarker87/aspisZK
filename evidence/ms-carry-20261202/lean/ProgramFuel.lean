import ProgramFinitePhases

/-! Fixed query caps for arbitrary Programs. Truncation is explicit (none),
and exact on any execution within budget. No bound on impossible answer
branches is inferred from a law-supported endpoint budget. -/
set_option autoImplicit false
namespace ManySpend.FiniteTree
open HonestCall ManySpend.TraceFold PTOP.PrivacyGame.Chain
variable {Q A R : Type} [DecidableEq Q]

def queries (H : Q → A) : Program Q A R → Nat
  | .done _ => 0
  | .ask q next => 1 + queries H (next (H q))

def cap : Nat → Program Q A R → Program Q A (Option R)
  | _, .done r => .done (some r)
  | 0, .ask _ _ => .done none
  | n+1, .ask q next => .ask q (fun a => cap n (next a))

theorem cap_bounded (n : Nat) (p : Program Q A R) : Bounded n (cap n p) := by
  induction n generalizing p with
  | zero => cases p <;> trivial
  | succ n ih => cases p with
    | done r => exact bounded_done _ _
    | ask q next => exact fun a => ih (next a)

theorem cap_exact (H : Q → A) (n : Nat) (p : Program Q A R)
    (within : queries H p ≤ n) : evalProgram H (cap n p) = some (evalProgram H p) := by
  induction n generalizing p with
  | zero => cases p with
    | done r => rfl
    | ask q next => simp only [queries] at within; omega
  | succ n ih => cases p with
    | done r => rfl
    | ask q next =>
      exact ih (next (H q)) (by simp only [queries] at within; omega)

theorem cap_over (H : Q → A) (n : Nat) (p : Program Q A R)
    (exceeded : n < queries H p) : evalProgram H (cap n p) = none := by
  induction n generalizing p with
  | zero => cases p with
    | done r => simp only [queries] at exceeded; omega
    | ask q next => rfl
  | succ n ih => cases p with
    | done r => simp only [queries] at exceeded; omega
    | ask q next =>
      exact ih (next (H q)) (by simp only [queries] at exceeded; omega)

/-- Every arbitrary Program now has a fixed-slot finite-carrier observer,
without an assumed all-branch bound on the original Program. -/
def cappedTree (D : Finset Q) (outside : Q → A) (n : Nat) (p : Program Q A R) :
    Tree ↥D A (Option R) n := compileOutside D outside n (cap n p) (cap_bounded n p)

theorem cappedTree_exact (D : Finset Q) (outside H : Q → A)
    (agree : ∀ q, q ∉ D → outside q = H q) (n : Nat) (p : Program Q A R)
    (within : queries H p ≤ n) :
    real (cappedTree D outside n p) (fun q => H q.val) = some (evalProgram H p) := by
  rw [cappedTree,compileOutside_run D outside H agree]
  exact cap_exact H n p within

end ManySpend.FiniteTree
#print axioms ManySpend.FiniteTree.cap_bounded
#print axioms ManySpend.FiniteTree.cap_exact
#print axioms ManySpend.FiniteTree.cap_over
#print axioms ManySpend.FiniteTree.cappedTree_exact
