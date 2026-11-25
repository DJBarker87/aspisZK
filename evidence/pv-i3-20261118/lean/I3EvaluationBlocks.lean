import I3EvaluationBlock
import I3InterpolationExact
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def evaluationBlocks (poly : Array aspis_core.field.QM31 28#usize) (x : QM31Exact) (n : Nat) : QM31Exact :=
  ∑ k ∈ Finset.range n, evaluationBlock poly x k*(x^4)^k

theorem evaluationBlocks_succ (poly : Array aspis_core.field.QM31 28#usize) (x : QM31Exact) (n : Nat) :
    evaluationBlocks poly x (n+1)=evaluationBlocks poly x n+evaluationBlock poly x n*(x^4)^n :=
  Finset.sum_range_succ _ _

theorem evaluationBlocks_flat (poly : Array aspis_core.field.QM31 28#usize) (x : QM31Exact) (n : Nat) :
    evaluationBlocks poly x n=∑ i ∈ Finset.range (4*n), absQM31 poly[i]!*x^i := by
  induction n with
  | zero => simp [evaluationBlocks]
  | succ n ih =>
    rw [evaluationBlocks_succ,ih,show 4*(n+1)=4*n+4 by omega,Finset.sum_range_add]
    apply congrArg (fun z : QM31Exact => (∑ i ∈ Finset.range (4*n), absQM31 poly[i]!*x^i)+z)
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,pow_add]
    unfold evaluationBlock
    rw [pow_mul]
    ring

theorem evaluationBlocks_qpoly (poly : Array aspis_core.field.QM31 28#usize) (x : QM31Exact) :
    evaluationBlocks poly x 7=(qpoly poly).eval x := by
  rw [evaluationBlocks_flat]
  unfold qpoly
  rw [Polynomial.eval_finsetSum]
  rw [←Fin.sum_univ_eq_sum_range (fun i : Nat => absQM31 poly[i]!*x^i) 28]
  apply Finset.sum_congr rfl
  intro i hi
  have hb : i.val<poly.val.length := by rw [poly.property]; exact i.isLt
  simp only [Polynomial.eval_monomial,Array.getElem!_Nat_eq]
  simp only [getElem!_pos,hb]

#print axioms evaluationBlocks_succ
#print axioms evaluationBlocks_flat
#print axioms evaluationBlocks_qpoly
end I3
