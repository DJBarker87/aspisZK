import I3CopyNativeState
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem copy_endpoints_polynomial
    (before after : CopyNativeState) (state : CopyPolyState) (link : CopyLink) (weight : aspis_core.field.M31)
    (patterns : Array aspis_core.field.QM31 14#usize) (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (shape : CopyLinkShape link) (cw : CanonM31 weight) (cb : CopyNativeCanonical before)
    (cp : ∀ q ∈ patterns.val, CanonQM31 q)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (high low pattern : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eb : CopyNativeReads before state x)
    (ep : ∀ i, (pattern i).eval x=absQM31 patterns[i]!)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!) (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (producer : aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint before.1 before.2.1 link.producer link.tag weight patterns selectors=
      ok (after.1,after.2.1))
    (consumer : aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint before.2.2.1 before.2.2.2 link.consumer link.tag weight patterns selectors=
      ok (after.2.2.1,after.2.2.2)) :
    CopyNativeCanonical after ∧ CopyNativeReads after (copyStepPolynomial high low pattern link (baseToQ (absM31 weight)) state) x := by
  obtain ⟨ctag,hp,hc⟩ := shape
  obtain ⟨cpv,cpw,ccv,ccw⟩ := cb
  obtain ⟨epv,epw,ecv,ecw⟩ := eb
  have hpslot : (core.convert.num.FromUsizeU8.from link.producer.slot).val<2 := by simpa using hp
  have hcslot : (core.convert.num.FromUsizeU8.from link.consumer.slot).val<2 := by simpa using hc
  obtain ⟨cpv',cpw',epv',epw'⟩ := endpoint_polynomial before.1 before.2.1 after.1 after.2.1 link.producer link.tag weight patterns selectors
    cpv cpw cp ch cl ctag cw hpslot state.pv state.pw pattern high low x epv epw ep eh el producer
  obtain ⟨ccv',ccw',ecv',ecw'⟩ := endpoint_polynomial before.2.2.1 before.2.2.2 after.2.2.1 after.2.2.2 link.consumer link.tag weight patterns selectors
    ccv ccw cp ch cl ctag cw hcslot state.cv state.cw pattern high low x ecv ecw ep eh el consumer
  refine ⟨⟨cpv',cpw',ccv',ccw'⟩,?_⟩
  dsimp only [CopyNativeReads,copyStepPolynomial]
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    by_cases hj : j<2
    · simp only [hj,↓reduceIte]
      exact (epv' ⟨j,hj⟩).symm
    · rw [if_neg hj,Polynomial.eval_zero,array_default_ge after.1 j (by change 2≤j; omega),absQM31_default]
  · intro j
    by_cases hj : j<2
    · simp only [hj,↓reduceIte]
      exact (epw' ⟨j,hj⟩).symm
    · rw [if_neg hj,Polynomial.eval_zero,array_default_ge after.2.1 j (by change 2≤j; omega),absQM31_default]
  · intro j
    by_cases hj : j<2
    · simp only [hj,↓reduceIte]
      exact (ecv' ⟨j,hj⟩).symm
    · rw [if_neg hj,Polynomial.eval_zero,array_default_ge after.2.2.1 j (by change 2≤j; omega),absQM31_default]
  · intro j
    by_cases hj : j<2
    · simp only [hj,↓reduceIte]
      exact (ecw' ⟨j,hj⟩).symm
    · rw [if_neg hj,Polynomial.eval_zero,array_default_ge after.2.2.2 j (by change 2≤j; omega),absQM31_default]

#print axioms copy_endpoints_polynomial
end I3
