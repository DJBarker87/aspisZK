import I3SemanticFourPrefixModel
import I3LiftM31
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem semantic_four_prefix_polynomial (platform : I1.PlatformWord64) (cloneRow : StdRangeCloneUsize19)
    (mapRow : StdArrayMapValueSelectors19) (mapPartial : StdArrayMapPartialScaleS7)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (feeCanon : CanonM31 sp.fee_amount)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (out : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (cs : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (cx : ∀ q ∈ openings.xor12_z.val, CanonQM31 q)
    (high low z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, (high j).eval x=absQM31 selectors.high[j]!)
    (el : ∀ j, (low j).eval x=absQM31 selectors.low[j]!)
    (ez : ∀ j, j < 16 → (z j).eval x=absQM31 openings.z[j]!)
    (es : ∀ j, j < 16 → (succ j).eval x=absQM31 openings.succ_z[j]!)
    (ex : ∀ j, j < 16 → (xor j).eval x=absQM31 openings.xor12_z[j]!)
    (success : nativeSemanticFourPrefix sp openings selectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 24 →
      (semanticFourPrefixPolynomial (C (baseToQ (absM31 sp.fee_amount))) sp.variant high low z succ xor j).eval x=absQM31 out[j]! := by
  unfold nativeSemanticFourPrefix at success
  obtain ⟨p1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨p2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨p3,h3,success⟩ := I1.bind_returns _ _ _ success
  have czero : ∀ q ∈ (Array.repeat 24#usize aspis_core.field.QM31.ZERO).val, CanonQM31 q :=
    I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon
  have ezero : ∀ j, j < (24#usize).val → (0 : Polynomial QM31Exact).eval x=
      absQM31 (Array.repeat 24#usize aspis_core.field.QM31.ZERO)[j]! := by
    intro j hj
    simp only [Array.getElem!_Nat_eq,Array.repeat_val,List.getElem!_replicate,hj,ite_true,absQM31_zero,Polynomial.eval_zero]
  obtain ⟨c1,e1⟩ := schedule_packed_polynomial platform cloneRow sp openings selectors _ p1 ch cl cz czero high low z (fun _ => 0) x
    (fun j _ => eh j) (fun j _ => el j) ez ezero h1
  obtain ⟨c2,e2⟩ := path_packed_polynomial platform cloneRow openings selectors p1 p2 ch cl cz cs c1 high low z succ
    (schedulePackedPolynomial sp.variant high low z (fun _ => 0)) x (fun j _ => eh j) (fun j _ => el j) ez es e1 h2
  obtain ⟨c3,e3⟩ := value_packed_polynomial platform mapRow mapPartial sp.fee_amount (nativeLiftM31 sp.fee_amount) (C (baseToQ (absM31 sp.fee_amount))) openings selectors p2 p3 ch cl cz cs cx c2 high low z succ xor
    (pathPackedPolynomial high low z succ (schedulePackedPolynomial sp.variant high low z (fun _ => 0))) x eh el ez es ex e2
    (nativeLiftM31_canonical _ feeCanon)
    (by simp only [Polynomial.eval_C,nativeLiftM31_decode]) (semantic_lift_m31 _) h3
  exact occupancy_packed_polynomial platform sp openings selectors p3 out ch cl cz c3 high low z
    (valuePackedPolynomial (C (baseToQ (absM31 sp.fee_amount))) high low z succ xor
      (pathPackedPolynomial high low z succ (schedulePackedPolynomial sp.variant high low z (fun _ => 0)))) x eh el ez e3 success

#print axioms semantic_four_prefix_polynomial
end I3
