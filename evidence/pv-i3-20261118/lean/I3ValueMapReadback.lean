import I3ValueMapSuccess
import I3InternalMapCanonical
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def valueSelectorPolynomial (high low : Nat → Polynomial QM31Exact) (k : Nat) :=
  rowSelectorPolynomial high low valueRowIndices[k]!

theorem value_selector_map_polynomial (mapRow : StdArrayMapValueSelectors19)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (out : Array aspis_core.field.QM31 3#usize)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (high low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, (high j).eval x=absQM31 selectors.high[j]!)
    (el : ∀ j, (low j).eval x=absQM31 selectors.low[j]!)
    (success : core.array.Array.map
      aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (Array.make 3#usize [0#usize,2#usize,4#usize]) selectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 3 →
      (valueSelectorPolynomial high low j).eval x=absQM31 out[j]! := by
  have h (k : Fin 3) := selector_row_polynomial selectors valueRowIndices[k.val]! out[k.val]!
    ch cl high low x eh el (mapRow selectors out success k)
  exact ⟨array_all_from_read out CanonQM31 (fun k => (h k).1),fun j hj => (h ⟨j,hj⟩).2.symm⟩

theorem valueSelectorPolynomial_degree (high low : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1) (k : Nat) :
    (valueSelectorPolynomial high low k).natDegree ≤ 2 :=
  rowSelectorPolynomial_degree high low _ 1 1 hh hl

#print axioms value_selector_map_polynomial
#print axioms valueSelectorPolynomial_degree
end I3
