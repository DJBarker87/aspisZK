import PathSuccessor
import PathInitial
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false

def inclusiveRow (lo hi h : Usize) : Result Bool :=
  ok (decide (lo ≤ h ∧ h ≤ hi))

theorem node_kind_true_boundary (h : Usize) :
    node_kind h = ok true ↔
      inclusiveRow 4#usize 24#usize h = ok true ∨
      (inclusiveRow 4#usize 24#usize h = ok false ∧
       inclusiveRow 33#usize 56#usize h = ok true) := by
  unfold node_kind inclusiveRow
  by_cases h1 : 4#usize ≤ h <;> by_cases h2 : h ≤ 24#usize <;>
    by_cases h3 : 33#usize ≤ h <;> by_cases h4 : h ≤ 56#usize <;>
    simp [h1, h2, h3, h4]

theorem node_kind_false_boundary (h : Usize) :
    node_kind h = ok false ↔
      inclusiveRow 4#usize 24#usize h = ok false ∧
      inclusiveRow 33#usize 56#usize h = ok false := by
  unfold node_kind inclusiveRow
  by_cases h1 : 4#usize ≤ h <;> by_cases h2 : h ≤ 24#usize <;>
    by_cases h3 : 33#usize ≤ h <;> by_cases h4 : h ≤ 56#usize <;>
    simp [h1, h2, h3, h4]

theorem zero_kind_false_boundary (p : RP) (h : Usize) :
    zero_kind p h = ok false ↔
      p.transfer = true ∨ (p.transfer = false ∧
        inclusiveRow 27#usize 29#usize h = ok false) := by
  unfold zero_kind inclusiveRow
  cases ht : p.transfer <;> by_cases h1 : 27#usize ≤ h <;> by_cases h2 : h ≤ 29#usize <;>
    simp [ht, h1, h2]

#print axioms node_kind_true_boundary
#print axioms node_kind_false_boundary
#print axioms zero_kind_false_boundary
end I2
