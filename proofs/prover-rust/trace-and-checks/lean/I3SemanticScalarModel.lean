import I3ScalarLanes
import I3SelectorRow
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def semanticAssetRowPolynomial (high low : Nat → Polynomial QM31Exact) (block : Usize) :=
  rowSelectorPolynomial high low (Usize.wrapping_add (Usize.wrapping_mul block 16#usize) 12#usize)

def semanticWithdrawalRowPolynomial (high low : Nat → Polynomial QM31Exact) :=
  rowSelectorPolynomial high low (Usize.wrapping_add (Usize.wrapping_mul 16#usize
    aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK) 2#usize)

def semanticScalarPolynomial (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (high low z : Nat → Polynomial QM31Exact) :=
  let diff := z 1-C (baseToQ (absM31 sp.asset_id))
  scalarLanePolynomial sp.variant (core.option.Option.is_some sp.withdrawal_amount)
    (semanticAssetRowPolynomial high low 2#usize*diff)
    (semanticAssetRowPolynomial high low 31#usize*diff)
    (semanticAssetRowPolynomial high low 28#usize*diff)
    (semanticWithdrawalRowPolynomial high low*(z 10-C (baseToQ (absM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32)))))

theorem semanticScalarPolynomial_degree (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (high low z : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1)
    (hz : ∀ j, (z j).natDegree ≤ 1) (j : Nat) : (semanticScalarPolynomial sp high low z j).natDegree ≤ 3 := by
  have hd : ∀ c k, (z k-C c).natDegree ≤ 1 := fun c k => (Polynomial.natDegree_sub_le _ _).trans
    (by simp only [Polynomial.natDegree_C]; have := hz k; omega)
  have ha : ∀ block, (semanticAssetRowPolynomial high low block).natDegree ≤ 2 :=
    fun _ => rowSelectorPolynomial_degree high low _ 1 1 hh hl
  have hw : (semanticWithdrawalRowPolynomial high low).natDegree ≤ 2 := rowSelectorPolynomial_degree high low _ 1 1 hh hl
  unfold semanticScalarPolynomial
  apply scalarLanePolynomial_degree
  · exact Polynomial.natDegree_mul_le.trans (by have := ha 2#usize; have := hd (baseToQ (absM31 sp.asset_id)) 1; omega)
  · exact Polynomial.natDegree_mul_le.trans (by have := ha 31#usize; have := hd (baseToQ (absM31 sp.asset_id)) 1; omega)
  · exact Polynomial.natDegree_mul_le.trans (by have := ha 28#usize; have := hd (baseToQ (absM31 sp.asset_id)) 1; omega)
  · exact Polynomial.natDegree_mul_le.trans (by have := hd (baseToQ (absM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))) 10; omega)

#print axioms semanticScalarPolynomial_degree
end I3
