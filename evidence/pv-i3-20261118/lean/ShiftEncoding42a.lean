import TerminalMatch42a
import I3StatementPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def shiftedPoint42 (point : List QM31Exact) (w : Fin 3) : List QM31Exact :=
  List.ofFn (fun i : Fin 10 => (statementPolynomial (fun j : Fin 10 => C (point.getD j.val 0)) w i).eval 0)

/-- ADDED statement for the linking lane about the public shift field only. -/
def PublicShift42 (shift : Fin 2 → List QM31Exact → List QM31Exact) : Prop :=
  ∀ point w, claimPoints shift point w = shiftedPoint42 point w

theorem eval_ite42 (b : Prop) [Decidable b] (p q : Polynomial QM31Exact) (x : QM31Exact) :
    (if b then p else q).eval x = if b then p.eval x else q.eval x := by
  split_ifs <;> rfl

theorem statement_coordinates42 (coord : Nat → Polynomial QM31Exact) (point : List QM31Exact) (z : QM31Exact)
    (hc : ∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0) (w : Fin 3) (i : Fin 10) :
    (statementPolynomial (fun i : Fin 10 => coord i.val) w i).eval z = (shiftedPoint42 point w).getD i.val 0 := by
  simp only [shiftedPoint42, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
  fin_cases w <;> simp [statementPolynomial, successorPolynomial, carryPolynomial, xorPolynomial,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod, eval_ite42, hc]

#print axioms statement_coordinates42
end I3
