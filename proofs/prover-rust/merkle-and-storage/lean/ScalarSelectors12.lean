import SelectorDraft6
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false

theorem scalar_node_false12 (std : StdRangeInclusiveContains) (h : Usize)
    (hh : h.val < 4 ∨ (25 ≤ h.val ∧ h.val ≤ 26)) : node_kind h = ok false := by
  apply (node_kind_false_boundary h).mpr
  constructor <;> rw [inclusiveRow_draft std]
  all_goals
    have hn : ¬((4#usize) ≤ h ∧ h ≤ 24#usize) := by change ¬(4 ≤ h.val ∧ h.val ≤ 24); omega
    have hn' : ¬((33#usize) ≤ h ∧ h ≤ 56#usize) := by change ¬(33 ≤ h.val ∧ h.val ≤ 56); omega
    simp only [hn,hn',decide_false]

theorem scalar_zero_false12 (std : StdRangeInclusiveContains) (p : RP) (h : Usize)
    (hh : h.val < 27) : zero_kind p h = ok false := by
  apply (zero_kind_false_boundary p h).mpr
  cases ht : p.transfer
  · right
    refine ⟨rfl,?_⟩
    rw [inclusiveRow_draft std]
    have hn : ¬((27#usize) ≤ h ∧ h ≤ 29#usize) := by change ¬(27 ≤ h.val ∧ h.val ≤ 29); omega
    simp only [hn,decide_false]
  · exact Or.inl rfl

#print axioms scalar_node_false12
#print axioms scalar_zero_false12
end I2
