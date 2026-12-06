import I3PreweightedReadback
import I3SemanticScheduleReadback
import I3SemanticScheduleDegree
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def schedulePackedPolynomial (variant : SemanticVariant) (high low opening old : Nat → Polynomial QM31Exact) :=
  preweightedPolynomial (preweightedPolynomial old (semanticSchedulePolynomial variant high low opening).1 0 16)
    (semanticSchedulePolynomial variant high low opening).2 16 16

theorem schedule_packed_polynomial (platform : I1.PlatformWord64) (cloneRow : StdRangeCloneUsize19)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (before out : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (high low opening old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, j < 64 → (high j).eval x=absQM31 selectors.high[j]!)
    (el : ∀ j, j < 16 → (low j).eval x=absQM31 selectors.low[j]!)
    (ez : ∀ j, j < 16 → (opening j).eval x=absQM31 openings.z[j]!)
    (eo : ∀ j, j < 24 → (old j).eval x=absQM31 before[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_schedule_lanes before sp openings selectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 24 →
      (schedulePackedPolynomial sp.variant high low opening old j).eval x=absQM31 out[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_schedule_lanes at success
  obtain ⟨⟨initial,absorption⟩,hparts,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨middle,hmiddle,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨ci,ca,ei,ea⟩ := semantic_schedule_polynomial platform cloneRow sp openings selectors initial absorption ch cl cz high low opening x eh el ez hparts
  obtain ⟨cm,em⟩ := add_preweighted_polynomial platform before middle 0#usize initial (by decide) (by decide)
    ci cb (semanticSchedulePolynomial sp.variant high low opening).1 old x ei eo hmiddle
  exact add_preweighted_polynomial platform middle out 16#usize absorption (by decide) (by decide)
    ca cm (semanticSchedulePolynomial sp.variant high low opening).2
    (preweightedPolynomial old (semanticSchedulePolynomial sp.variant high low opening).1 0 16) x ea em success

theorem schedulePackedPolynomial_degree (variant : SemanticVariant) (high low opening old : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1)
    (hz : ∀ j, (opening j).natDegree ≤ 1) (ho : ∀ j, (old j).natDegree ≤ 26) (j : Nat) :
    (schedulePackedPolynomial variant high low opening old j).natDegree ≤ 26 := by
  have hs := semanticSchedulePolynomial_degree variant high low opening hh hl hz
  apply preweightedPolynomial_degree
  · intro k
    exact preweightedPolynomial_degree _ _ _ _ k 26 ho (fun i => (hs i).1.trans (by decide))
  · exact fun i => (hs i).2.trans (by decide)

#print axioms schedule_packed_polynomial
#print axioms schedulePackedPolynomial_degree
end I3
