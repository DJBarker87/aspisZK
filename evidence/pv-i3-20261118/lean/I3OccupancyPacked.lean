import I3OccupancyReadback
import I3OccupancyDegree
import I3PreweightedReadback
import I3ResultValue
import I3SemanticScheduleModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def occupancyInputPolynomial (high low : Nat → Polynomial QM31Exact) := rowSelectorPolynomial high low
  (successfulValue aspis_statement.pool_v1.pair_forest_semantic_terminal.INPUT_OCCUPANCY_ROW)
def occupancyOutputPolynomial (high low : Nat → Polynomial QM31Exact) := rowSelectorPolynomial high low
  (successfulValue aspis_statement.pool_v1.pair_forest_semantic_terminal.OUTPUT_OCCUPANCY_ROW)
def occupancyExpected (variant : SemanticVariant) := baseToQ (absM31 (successfulValue
  (aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output variant)))
def occupancyPackedPolynomial (variant : SemanticVariant) (high low p old : Nat → Polynomial QM31Exact) :=
  preweightedPolynomial old (occupancyPolynomial (occupancyInputPolynomial high low)
    (occupancyOutputPolynomial high low) (occupancyExpected variant) p) 0 12

theorem occupancy_packed_polynomial (platform : I1.PlatformWord64)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (before out : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (high low p old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, (high j).eval x=absQM31 selectors.high[j]!)
    (el : ∀ j, (low j).eval x=absQM31 selectors.low[j]!)
    (ez : ∀ j, j < 16 → (p j).eval x=absQM31 openings.z[j]!)
    (eo : ∀ j, j < 24 → (old j).eval x=absQM31 before[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_occupancy_lanes before sp openings selectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 24 →
      (occupancyPackedPolynomial sp.variant high low p old j).eval x=absQM31 out[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_occupancy_lanes at success
  obtain ⟨rowi,hrowi,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨input,hinput,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨rowo,hrowo,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨output,houtput,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨expected,hexpected,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨lanes,hlanes,success⟩ := I1.bind_returns _ _ _ success
  have eri := successfulValue_eq _ _ hrowi
  have ero := successfulValue_eq _ _ hrowo
  have ere := successfulValue_eq _ _ hexpected
  obtain ⟨ci,ei⟩ := selector_row_polynomial selectors rowi input ch cl high low x eh el hinput
  obtain ⟨co,eout⟩ := selector_row_polynomial selectors rowo output ch cl high low x eh el houtput
  have ce : CanonM31 expected := by
    cases hv : sp.variant <;> simp only [hv,aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output] at hexpected
    all_goals cases Result.ok_injective hexpected; unfold CanonM31; decide
  obtain ⟨cc,ec⟩ := occupancy_lanes_polynomial platform input output expected openings.z ci co ce cz
    (occupancyInputPolynomial high low) (occupancyOutputPolynomial high low) p x
    (by simpa only [occupancyInputPolynomial,eri] using ei) (by simpa only [occupancyOutputPolynomial,ero] using eout) ez lanes hlanes
  apply add_preweighted_polynomial platform before out 0#usize lanes (by decide) (by decide) cc cb
    (occupancyPolynomial (occupancyInputPolynomial high low) (occupancyOutputPolynomial high low) (occupancyExpected sp.variant) p) old x
    ?_ eo success
  simpa only [occupancyExpected,ere,show (12#usize).val=12 from rfl] using ec

theorem occupancyPackedPolynomial_degree (variant : SemanticVariant) (high low p old : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1)
    (hp : ∀ j, (p j).natDegree ≤ 1) (ho : ∀ j, (old j).natDegree ≤ 26) (j : Nat) :
    (occupancyPackedPolynomial variant high low p old j).natDegree ≤ 26 := by
  apply preweightedPolynomial_degree _ _ _ _ j 26 ho
  intro k
  apply (occupancyPolynomial_degree _ _ _ _ (rowSelectorPolynomial_degree high low _ 1 1 hh hl)
    (rowSelectorPolynomial_degree high low _ 1 1 hh hl) hp k).trans (by decide)

#print axioms occupancy_packed_polynomial
#print axioms occupancyPackedPolynomial_degree
end I3
