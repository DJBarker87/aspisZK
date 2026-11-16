import AspisWeightsSelectedJoin

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation AspisFuture.StageD
open AspisR1.SelectedOpeningFunctionals
open scoped BigOperators
noncomputable section

/-- Constructor and mle_at compose; only source inputs and model/table
representation identities remain as caller obligations. -/
theorem weights_constructed_mle_refines
    (alpha : Array aspis_core.field.QM31 10#usize) (ha : ∀ j, CanonQM31 (arrayAt alpha j))
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (hz : ∀ k, CanonQM31 (arrayAt z k).x ∧ CanonQM31 (arrayAt z k).y)
    (cs : List WideExact) (zs : Fin 2 → AspisR0.ChordGeometry.Point WideExact)
    (ea : ∀ j, algebraMap QM31Exact WideExact (absQM31 (arrayAt alpha j)) = AspisR1.SelectedOpeningFunctionals.alpha cs j)
    (ez : ∀ k, algebraMap QM31Exact WideExact (absQM31 (arrayAt z k).x) = (zs k).val.1 ∧
      algebraMap QM31Exact WideExact (absQM31 (arrayAt z k).y) = (zs k).val.2)
    (a0 a1 kappa : aspis_core.field.wide_exact.WideExact)
    (h0 : CanonE a0) (h1 : CanonE a1) (hk : CanonE kappa)
    (r0 r1 r2 r3 r4 r5 : WideExact)
    (eq : Array aspis_core.field.QM31 64#usize) (he : ∀ j, CanonQM31 (arrayAt eq j))
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize)
    (hd : ∀ d m, CanonQM31 (arrayAt (arrayAt digits d) m))
    (ee : ∀ j : Fin 64, algebraMap QM31Exact WideExact (absQM31 (arrayAt eq j)) =
      eqw (RingHom.id WideExact) [r0,r1,r2,r3,r4,r5] j.val)
    (ed : ∀ d m, algebraMap QM31Exact WideExact (absQM31 (arrayAt (arrayAt digits d) m)) =
      weightsDigitWeights r0 r1 r2 r3 r4 r5 d m) :
    ∃ w value, weights.Weights.new transport.Variant.S2 alpha z = .ok (.Ok w) ∧
      weights.Weights.mle_at w (Array.to_slice (Array.make 2#usize [a0,a1])) kappa eq digits = .ok (.Ok value) ∧
      CanonE value ∧ absE value = AspisWeightsModel.optimizedRelWMle cs zs
        (absE kappa) (absE a0) (absE a1) r0 r1 r2 r3 r4 r5 := by
  obtain ⟨w,hw,hv,cf,cx,ex,cp,ep,ef⟩ := weights_new_refines transport.Variant.S2 alpha ha z hz
  have hf : ∀ k d m, algebraMap QM31Exact WideExact (weightsFactorAbs w.factors k d m) =
      weightsSelectedFactor cs zs k d m := by
    intro k d m
    rw [ef]
    exact weights_constructor_embedding _ z cs zs ea ez k d m
  have hx0 : algebraMap QM31Exact WideExact (absQM31 (arrayAt w.extra ⟨0,by scalar_tac⟩)) =
      AspisR1.SelectedOpeningFunctionals.alpha cs 8 := by
    rw [ex]
    exact ea ⟨8,by scalar_tac⟩
  have hx1 : algebraMap QM31Exact WideExact (absQM31 (arrayAt w.extra ⟨1,by scalar_tac⟩)) =
      AspisR1.SelectedOpeningFunctionals.alpha cs 9 := by
    rw [ex]
    exact ea ⟨9,by scalar_tac⟩
  obtain ⟨value,hvalue,cvalue,evalue⟩ := weights_mle_at_refines w hv cf cx a0 a1 kappa h0 h1 hk eq he digits hd
  refine ⟨w,value,hw,hvalue,cvalue,?_⟩
  rw [evalue,weights_computed_parts_selected w (absE a0) (absE a1) r0 r1 r2 r3 r4 r5 cs zs eq digits hf hx0 hx1 ee ed]
  rfl

#print axioms weights_constructed_mle_refines
end
end AspisRefine
