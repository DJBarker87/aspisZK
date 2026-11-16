import AspisPreparedSamplerFacts

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisRefine.Relation
noncomputable section

/-- Native producer facts needed by Weights. Successful Prepared.new transfers
the actual semantic fields and variant and supplies canonical alpha/kappa.
No claim arithmetic, semantic canonicality or model-data equality is assumed. -/
theorem weights_prepared_native_inputs (H : Oracle)
    (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    p.variant = v.variant ∧ p.semantic_alpha = sem.alpha ∧ p.z = sem.z ∧
      CanonE p.kappa ∧ ∀ j, CanonE (arrayAt p.alpha j) := by
  rw [prepared_new_split] at h
  obtain ⟨r,hr,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => have he := Result.ok_injective h; cases he
  | Ok out =>
    unfold preparedFinish at h
    obtain ⟨powers,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
    cases r with
    | Err e => have he := Result.ok_injective h; cases he
    | Ok claim =>
      have he := Result.ok_injective h
      cases he
      refine ⟨rfl,rfl,rfl,SamplerFact_kappa (dig H) sem v () out hr,?_⟩
      intro j
      have hj : j.val < 2 := j.isLt
      interval_cases hval : j.val
      · simpa [arrayAt,hval] using SamplerFact_alpha0 (dig H) sem v () out hr
      · simpa [arrayAt,hval] using SamplerFact_alpha1 (dig H) sem v () out hr

#print axioms weights_prepared_native_inputs
end
end AspisRefine
