import I3SemanticFourPrefixModel
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

theorem semanticFourPrefixPolynomial_degree (fee : Polynomial QM31Exact) (hf : fee.natDegree ≤ 0)
    (variant : SemanticVariant) (high low z succ xor : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1)
    (hz : ∀ j, (z j).natDegree ≤ 1) (hs : ∀ j, (succ j).natDegree ≤ 10)
    (hx : ∀ j, (xor j).natDegree ≤ 1) (j : Nat) :
    (semanticFourPrefixPolynomial fee variant high low z succ xor j).natDegree ≤ 26 := by
  apply occupancyPackedPolynomial_degree variant high low z _ hh hl hz _ j
  intro k
  apply valuePackedPolynomial_degree fee hf high low z succ xor _ hh hl hz hs hx _ k
  intro l
  apply pathPackedPolynomial_degree high low z succ _ hh hl hz hs _ l
  intro m
  exact schedulePackedPolynomial_degree variant high low z (fun _ => 0) hh hl hz (by intro; simp) m

#print axioms semanticFourPrefixPolynomial_degree
end I3
