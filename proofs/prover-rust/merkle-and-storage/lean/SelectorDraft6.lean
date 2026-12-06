import StdRangeRow
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false

theorem inclusiveRow_draft (row : StdRangeInclusiveContains) (lo hi x : Usize) :
    inclusiveRow lo hi x = ok (decide (lo ≤ x ∧ x ≤ hi)) := by
  simpa only [core.ops.range.RangeInclusive.new, bind_ok, inclusiveRow] using row lo hi x

theorem node_kind_true_draft (row : StdRangeInclusiveContains) (h : Usize)
    (hh : (4 ≤ h.val ∧ h.val ≤ 24) ∨ (33 ≤ h.val ∧ h.val ≤ 56)) :
    node_kind h = ok true := by
  apply (node_kind_true_boundary h).mpr
  rcases hh with hh | hh
  · left
    rw [inclusiveRow_draft row]
    have : (4#usize) ≤ h ∧ h ≤ (24#usize) := by change 4 ≤ h.val ∧ h.val ≤ 24; exact hh
    simp [this]
  · by_cases hfirst : 4 ≤ h.val ∧ h.val ≤ 24
    · left
      rw [inclusiveRow_draft row]
      have : (4#usize) ≤ h ∧ h ≤ (24#usize) := hfirst
      simp [this]
    · right
      constructor
      · rw [inclusiveRow_draft row]
        have : ¬ ((4#usize) ≤ h ∧ h ≤ (24#usize)) := hfirst
        exact congrArg (fun b => (ok b : Result Bool)) (decide_eq_false this)
      · rw [inclusiveRow_draft row]
        have : (33#usize) ≤ h ∧ h ≤ (56#usize) := hh
        simp [this]

theorem path_node_kind_draft (row : StdRangeInclusiveContains)
    (platform : I1.PlatformWord64) (l : Usize) (hl : l.val < 24) :
    node_kind (pathNode l) = ok true := by
  apply node_kind_true_draft row
  unfold pathNode
  split
  · left
    rw [wrap_add_small platform l 4#usize (by simp; omega)]
    change 4 ≤ l.val + 4 ∧ l.val + 4 ≤ 24
    omega
  · right
    rw [wrap_add_small platform l 33#usize (by simp; omega)]
    change 33 ≤ l.val + 33 ∧ l.val + 33 ≤ 56
    omega

theorem initial_node_kind_draft (row : StdRangeInclusiveContains) :
    node_kind 3#usize = ok false := by
  apply (node_kind_false_boundary _).mpr
  constructor <;> rw [inclusiveRow_draft row] <;> rfl

theorem initial_zero_kind_draft (row : StdRangeInclusiveContains) (p : RP) :
    zero_kind p 3#usize = ok false := by
  apply (zero_kind_false_boundary p _).mpr
  cases ht : p.transfer
  · right; refine ⟨rfl,?_⟩; rw [inclusiveRow_draft row]; rfl
  · exact Or.inl rfl

#print axioms inclusiveRow_draft
#print axioms path_node_kind_draft
#print axioms initial_node_kind_draft
#print axioms initial_zero_kind_draft
end I2
