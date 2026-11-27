import I3PublicDigestModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem digest_selected_binding_polynomial (platform : I1.PlatformWord64)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (opened : SixteenQ) (row start : Usize) (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ opened.val, CanonQM31 q) (ce : ∀ q ∈ expected.val, CanonM31 q)
    (hb : start.val+8 ≤ 16) (high low z old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!)
    (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (ez : ∀ i, i < 16 → (z i).eval x=absQM31 opened[i]!)
    (before out : Array aspis_core.field.QM31 8#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ i, i < 8 → (old i).eval x=absQM31 before[i]!)
    (q : aspis_core.field.QM31)
    (hq : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors row=ok q)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding before q opened start expected tweak=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ i, i < 8 →
      (digestPrefixPolynomial old z (rowSelectorPolynomial high low row) start.val expected tweak 8 i).eval x=absQM31 out[i]! := by
  obtain ⟨cq,eq⟩ := selector_row_polynomial selectors row q ch cl high low x eh el hq
  exact digest_binding_polynomial platform q opened start expected tweak cq cz ce hb old z
    (rowSelectorPolynomial high low row) x eq ez before out cb eb success

#print axioms digest_selected_binding_polynomial
end I3
