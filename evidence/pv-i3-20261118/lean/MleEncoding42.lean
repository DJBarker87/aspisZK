import ColumnEncoding42
import GenericMle42
import I3StatementPolynomial
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local instance] AspisV8R15.ExactTowerBase.m31PrimeFact AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local irreducible] encodeColumns42 encodedLane42 rowEquiv42 rowBits42 mle mlePolynomial

theorem tensor_encoding42 (coord : Fin 10 → Polynomial QM31Exact) (point : List QM31Exact) (z : QM31Exact)
    (hc : ∀ i : Fin 10, (coord i).eval z = point.getD i.val 0) (r : Fin 1024) :
    (tensorPolynomial coord r.val).eval z =
      ∏ i : Fin 10, if rowBits42 r i then point.getD i.val 0 else 1-point.getD i.val 0 := by
  unfold tensorPolynomial
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : r.val/2^(9-i.val)%2=0 <;>
    simp [rowBits42, h, Polynomial.eval_sub, hc]

theorem encodeColumns42_cell_nat (columns : Columns QM31Exact 10) (l : Fin 29) (r : Fin 1024) :
    absQM31 (((encodeColumns42 columns)[l.val]!).val[r.val]!) = columns l (rowBits42 r) := by
  rw [encodeColumns42_lane]
  exact encodedLane42_cell (columns l) r

theorem lane_encoding42 (columns : Columns QM31Exact 10) (coord : Fin 10 → Polynomial QM31Exact)
    (point : List QM31Exact) (z : QM31Exact)
    (hc : ∀ i : Fin 10, (coord i).eval z = point.getD i.val 0) (l : Fin 29) :
    (lanePolynomial (encodeColumns42 columns) coord l).eval z = mle (columns l) point := by
  unfold lanePolynomial
  apply mlePolynomial_model42 _ (columns l) coord point z hc
  intro r
  rw [←qm31_list_get_coherent42]
  exact encodeColumns42_cell_nat columns l r

#print axioms lane_encoding42
#print axioms encodeColumns42_cell_nat
end I3
