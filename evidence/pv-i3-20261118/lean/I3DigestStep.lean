import I3DigestTarget
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem digest_step_polynomial (platform : I1.PlatformWord64)
    (selector : aspis_core.field.QM31) (opened : SixteenQ) (start : Usize)
    (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool)
    (cs : CanonQM31 selector) (cz : ∀ q ∈ opened.val, CanonQM31 q)
    (ce : ∀ q ∈ expected.val, CanonM31 q) (hb : start.val+8 ≤ 16)
    (old p : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact) (x : QM31Exact)
    (es : absQM31 selector=s.eval x) (ez : ∀ j, j < 16 → (p j).eval x=absQM31 opened[j]!)
    (it it1 : core.ops.range.Range Usize) (lane : Usize) (hl : lane.val < 8)
    (before : Array aspis_core.field.QM31 8#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ j, j < 8 → (digestPrefixPolynomial old p s start.val expected tweak lane.val j).eval x=absQM31 before[j]!)
    (flow : ControlFlow ((core.ops.range.Range Usize) × (Array aspis_core.field.QM31 8#usize)) (Array aspis_core.field.QM31 8#usize))
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize it=ok (some lane,it1))
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop.body
      selector opened start expected tweak it before=ok flow) :
    ∃ out, flow=.cont (it1,out) ∧ (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 8 →
      (digestPrefixPolynomial old p s start.val expected tweak (lane.val+1) j).eval x=absQM31 out[j]! := by
  have eidx : (Usize.wrapping_add start lane).val=start.val+lane.val := I2.wrap_add_small platform start lane (by omega)
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop.body at success
  simp only [hn,lift,bind_ok] at success
  obtain ⟨target,ht,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨it2,target1⟩,hpair,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,hq2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,hq3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q4,hq4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q5,hq5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨out,hout,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨eit,ct,et⟩ := digest_target_pair platform expected ce lane hl tweak target target1 it1 it2 ht
    (by simpa only [bind_tc_eq,bind_ok] using hpair)
  obtain ⟨cq,eq⟩ := array_index_polynomial before cb (digestPrefixPolynomial old p s start.val expected tweak lane.val) x eb lane hl q hq
  rw [digestPrefixPolynomial_frame old p s start.val expected tweak lane.val lane.val le_rfl] at eq
  obtain ⟨cq1,eq1⟩ := array_index_polynomial opened cz p x ez _ (by rw [eidx]; change start.val+lane.val < 16; omega) q1 hq1
  rw [eidx] at eq1
  have elift : q2=nativeLiftM31 target1 := Result.ok_injective (hq2.symm.trans (semantic_lift_m31 target1))
  have cq2 : CanonQM31 q2 := by rw [elift]; exact nativeLiftM31_canonical target1 ct
  have eq2 : absQM31 q2=(C (digestExpectedField expected tweak lane.val)).eval x := by
    rw [elift,nativeLiftM31_decode,et,Polynomial.eval_C]
  obtain ⟨cq3,eq3⟩ := qm31_sub_polynomial q1 q2 q3 cq1 cq2 (p (start.val+lane.val))
    (C (digestExpectedField expected tweak lane.val)) x eq1 eq2 hq3
  obtain ⟨cq4,eq4⟩ := qm31_mul_polynomial selector q3 q4 cs cq3 s
    (p (start.val+lane.val)-C (digestExpectedField expected tweak lane.val)) x es eq3 hq4
  obtain ⟨cq5,eq5⟩ := qm31_add_polynomial q q4 q5 cq cq4 (old lane.val)
    (s*(p (start.val+lane.val)-C (digestExpectedField expected tweak lane.val))) x eq eq4 hq5
  obtain ⟨co,eo⟩ := array_update_polynomial before out lane hl q5 cb cq5
    (digestPrefixPolynomial old p s start.val expected tweak lane.val)
    (old lane.val+s*(p (start.val+lane.val)-C (digestExpectedField expected tweak lane.val))) x eb eq5.symm hout
  refine ⟨out,?_,co,fun j hj => by rw [digestPrefixPolynomial_succ]; exact eo j hj⟩
  have ef := (Result.ok_injective success).symm
  simpa only [eit] using ef

#print axioms digest_step_polynomial
end I3
