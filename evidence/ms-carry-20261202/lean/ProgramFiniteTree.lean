import ProgrammedTraceFold
import PrivacyGame5

/-! A supported, bounded Program becomes a fixed-budget finite-carrier Tree.
This includes the patch-maintaining trace fold. Bounds and support quantify
over every answer branch, not merely endpoint executions under a draw law.
No projection loses public requests, receipts, stores or observations. -/
set_option autoImplicit false
namespace ManySpend.FiniteTree
open HonestCall HonestCall.Rev2 ManySpend.TraceFold PTOP.PrivacyGame.Chain
variable {Q A R : Type} [DecidableEq Q]

def Supported (D : Finset Q) : Program Q A R → Prop
  | .done _ => True
  | .ask q next => q ∈ D ∧ ∀ a, Supported D (next a)

def Bounded : Nat → Program Q A R → Prop
  | _, .done _ => True
  | 0, .ask _ _ => False
  | n+1, .ask _ next => ∀ a, Bounded n (next a)

theorem bounded_done (n : Nat) (r : R) : Bounded n (Program.done (Q := Q) (A := A) r) := by
  cases n <;> trivial

def compile (D : Finset Q) : (n : Nat) → (p : Program Q A R) →
    Bounded n p → Supported D p → Tree ↥D A R n
  | 0, .done r, _, _ => .done r
  | 0, .ask _ _, h, _ => False.elim h
  | n+1, .done r, _, _ => .skip (compile D n (.done r) (bounded_done n r) trivial)
  | n+1, .ask q next, h, s =>
      .ask .base ⟨q,s.1⟩ (fun a => compile D n (next a) (h a) (s.2 a))

theorem compile_run (D : Finset Q) (n : Nat) (p : Program Q A R)
    (h : Bounded n p) (s : Supported D p) (H : Q → A) :
    real (compile D n p h s) (fun q => H q.val) = evalProgram H p := by
  induction n generalizing p with
  | zero => cases p with
    | done r => rfl
    | ask q next => exact False.elim h
  | succ n ih => cases p with
    | done r => exact ih (.done r) (bounded_done n r) trivial
    | ask q next => exact ih (next (H q)) (h (H q)) (s.2 (H q))

/-- Exact full-receipt transport, including the programmed continuation. -/
theorem fold_tree_run {Public Request Publication Ctx Z : Type}
    (D : Finset Q) (n : Nat) (T : PTrace Public Request Publication Q A Ctx Z)
    (st : OracleState Q A) (h : Bounded n (fold T st))
    (s : Supported D (fold T st)) (H : Q → A) :
    real (compile D n (fold T st) h s) (fun q => H q.val) = T.runFrom H st := by
  rw [compile_run, fold_run]

/-- A second global oracle extending the same finite table gives the same
complete result. This permits extension outside the carrier without loss. -/
theorem supported_congr (D : Finset Q) (p : Program Q A R) (s : Supported D p)
    (H K : Q → A) (eq : ∀ q ∈ D, H q = K q) : evalProgram H p = evalProgram K p := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [evalProgram, eq q s.1]
    exact ih (K q) (s.2 (K q))

/-- Arbitrary observer addresses outside D are hard-wired in the rest of the
draw. They are not required to lie in the provider's address union. The slot
is still consumed, so the original all-query budget remains a valid bound. -/
def compileOutside (D : Finset Q) (outside : Q → A) : (n : Nat) →
    (p : Program Q A R) → Bounded n p → Tree ↥D A R n
  | 0, .done r, _ => .done r
  | 0, .ask _ _, h => False.elim h
  | n+1, .done r, _ => .skip (compileOutside D outside n (.done r) (bounded_done n r))
  | n+1, .ask q next, h => if hq : q ∈ D then
      .ask .base ⟨q,hq⟩ (fun a => compileOutside D outside n (next a) (h a))
    else .skip (compileOutside D outside n (next (outside q)) (h (outside q)))

theorem compileOutside_run (D : Finset Q) (outside H : Q → A)
    (agree : ∀ q, q ∉ D → outside q = H q)
    (n : Nat) (p : Program Q A R) (h : Bounded n p) :
    real (compileOutside D outside n p h) (fun q => H q.val) = evalProgram H p := by
  induction n generalizing p with
  | zero => cases p with
    | done r => rfl
    | ask q next => exact False.elim h
  | succ n ih => cases p with
    | done r => exact ih (.done r) (bounded_done n r)
    | ask q next =>
      by_cases hq : q ∈ D
      · simpa only [compileOutside, dif_pos hq, real, evalProgram] using ih (next (H q)) (h (H q))
      · simpa only [compileOutside, dif_neg hq, real, evalProgram, agree q hq] using
          ih (next (H q)) (h (H q))

/-- This theorem applies to ANY bounded campaign fold, without assuming that
the caller's addresses are in AU. Independence of outside from the selected
finite oracle table is a law premise, not a consequence of this equality. -/
theorem fold_outside_tree_run {Public Request Publication Ctx Z : Type}
    (D : Finset Q) (outside H : Q → A) (agree : ∀ q, q ∉ D → outside q = H q)
    (n : Nat) (T : PTrace Public Request Publication Q A Ctx Z)
    (st : OracleState Q A) (h : Bounded n (fold T st)) :
    real (compileOutside D outside n (fold T st) h) (fun q => H q.val) = T.runFrom H st := by
  rw [compileOutside_run D outside H agree, fold_run]

end ManySpend.FiniteTree
#print axioms ManySpend.FiniteTree.compile_run
#print axioms ManySpend.FiniteTree.fold_tree_run
#print axioms ManySpend.FiniteTree.supported_congr
#print axioms ManySpend.FiniteTree.compileOutside_run
#print axioms ManySpend.FiniteTree.fold_outside_tree_run
