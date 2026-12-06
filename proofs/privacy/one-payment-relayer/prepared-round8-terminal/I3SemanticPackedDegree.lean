import I3SemanticPackedModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem semanticPackedPolynomial_degree
    (sp : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (high low z succ xor digest : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1)
    (hz : ∀ j, (z j).natDegree ≤ 1) (hs : ∀ j, (succ j).natDegree ≤ 10)
    (hx : ∀ j, (xor j).natDegree ≤ 1) (hd : ∀ j, (digest j).natDegree ≤ 3) (j : Nat) :
    (semanticPackedPolynomial sp high low z succ xor digest j).natDegree ≤ 26 := by
  apply preweightedPolynomial_degree
  · intro k
    exact preweightedPolynomial_degree _ _ _ _ k 26
      (semanticFourPrefixPolynomial_degree (C (baseToQ (absM31 sp.fee_amount))) (by simp) sp.variant high low z succ xor hh hl hz hs hx)
      (fun i => (hd i).trans (by decide))
  · exact fun k => (semanticScalarPolynomial_degree sp high low z hh hl hz k).trans (by decide)

#print axioms semanticPackedPolynomial_degree
end I3
