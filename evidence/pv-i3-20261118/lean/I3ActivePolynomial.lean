import I3MaskSumReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

abbrev activeRowMasks := aspis_statement.pool_v1.pair_forest_copy_terminal.constants.ACTIVE_ROW_MASKS

def activeCellPolynomial (high low : Nat → Polynomial QM31Exact) (b : Nat) :=
  if activeRowMasks[b]! != 0#u16 then high b*maskSumPolynomial low activeRowMasks[b]! else 0

def activePrefixPolynomial (high low : Nat → Polynomial QM31Exact) (k : Nat) :=
  ∑ b ∈ Finset.range k, activeCellPolynomial high low b

theorem activeCellPolynomial_degree (high low : Nat → Polynomial QM31Exact) (dh dl b : Nat)
    (hh : ∀ i, (high i).natDegree≤dh) (hl : ∀ i, (low i).natDegree≤dl) :
    (activeCellPolynomial high low b).natDegree≤dh+dl := by
  unfold activeCellPolynomial
  split_ifs
  · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hh _) (maskSumPolynomial_degree low dl hl _))
  · simp

theorem activePrefixPolynomial_degree (high low : Nat → Polynomial QM31Exact) (dh dl k : Nat)
    (hh : ∀ i, (high i).natDegree≤dh) (hl : ∀ i, (low i).natDegree≤dl) :
    (activePrefixPolynomial high low k).natDegree≤dh+dl := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact activeCellPolynomial_degree high low dh dl i hh hl

#print axioms activeCellPolynomial_degree
#print axioms activePrefixPolynomial_degree
end I3
