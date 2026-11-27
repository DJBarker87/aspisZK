import AspisDigPreparedScalarValues

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

theorem prepared_new_scalar_fields (H : Oracle) (sem : r1_semantic.Verified Unit)
    (v : verifier.View) (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    ∃ out : Relation.PreparedSamples,
      Relation.preparedSamples (dig H) sem v () = .ok (.Ok out) ∧
      p.kappa = out.kappa ∧ p.alpha = Array.make 2#usize [out.alpha0,out.alpha1] := by
  rw [Relation.prepared_new_split] at h
  obtain ⟨r,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e => have he := Result.ok_injective h; cases he
  | Ok out =>
    unfold Relation.preparedFinish at h
    obtain ⟨powers,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨r,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r with
    | Err e => have he := Result.ok_injective h; cases he
    | Ok claim =>
      have he := Result.ok_injective h
      cases he
      exact ⟨out,hr,rfl,rfl⟩


#print axioms prepared_new_scalar_fields
end AspisRefine.Messages
end
