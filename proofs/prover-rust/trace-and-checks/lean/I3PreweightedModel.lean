import I3UnalignedPackModel
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def preweightedPrefixPolynomial (old values : Nat → Polynomial QM31Exact) (start count first next j : Nat) :=
  if first ≤ j ∧ j < next then old j+unalignedPackedPolynomial values start count j else old j

theorem preweightedPrefixPolynomial_step (old values : Nat → Polynomial QM31Exact) (start count first next j : Nat)
    (hn : first ≤ next) :
    updatePolynomial (preweightedPrefixPolynomial old values start count first next) next
      (preweightedPrefixPolynomial old values start count first next next+unalignedPackedPolynomial values start count next) j=
      preweightedPrefixPolynomial old values start count first (next+1) j := by
  by_cases hj : j=next
  · subst j
    simp [preweightedPrefixPolynomial,updatePolynomial,hn]
  · have he : (first ≤ j ∧ j < next+1) ↔ (first ≤ j ∧ j < next) := by omega
    simp only [updatePolynomial,if_neg hj,preweightedPrefixPolynomial,he]

theorem preweightedPrefixPolynomial_degree (old values : Nat → Polynomial QM31Exact) (start count first next j d : Nat)
    (ho : ∀ k, (old k).natDegree ≤ d) (hv : ∀ k, (values k).natDegree ≤ d) :
    (preweightedPrefixPolynomial old values start count first next j).natDegree ≤ d := by
  unfold preweightedPrefixPolynomial
  split_ifs
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le (ho j) (unalignedPackedPolynomial_degree values start count j d hv))
  · exact ho j

#print axioms preweightedPrefixPolynomial_step
#print axioms preweightedPrefixPolynomial_degree
end I3
