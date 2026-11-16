import AspisDigPreparedGammaValues
import AspisPreparedValues

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1
open AspisRefine.Relation

 theorem prepared_new_claim_value (H : Oracle) (sem : r1_semantic.Verified Unit)
    (hsem : CanonSem sem) (v : verifier.View) (ys : Fin 29 → AspisWideTower.WideExact)
    (hlen : 928 ≤ v.y1.val.length)
    (hys : ∀ l : Fin 29, FoldedLeafCodec.decodeWide (codecModelBytes (fieldChunk v.y1 l.val)) = some (ys l))
    (hi : CanonE v.inactive)
    (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize) (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    ∃ out : PreparedSamples,
      preparedSamples (dig H) sem v () = .ok (.Ok out) ∧
      p.gamma = out.gamma ∧ p.kappa = out.kappa ∧ CanonE p.claim ∧
      absE p.claim = JointFunctionalBinding.claimedValue
        (fun j l => claimY sem ys (Usize.ofNat j.val (by scalar_tac)) l)
        (absE v.inactive) (absE p.gamma) (absE p.kappa) := by
  rw [prepared_new_split] at h
  obtain ⟨r,hr,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => have he := Result.ok_injective h; cases he
  | Ok out =>
    obtain ⟨p',g',hp,cg,ck,cr,eg,ek,er,a0,a1,ca0,ca1,cc,ec,gg⟩ :=
      prepared_finish_refines (dig H) sem hsem v ys hlen hys hi out
        (SamplerFact_gamma (dig H) sem v () out hr)
        (SamplerFact_kappa (dig H) sem v () out hr)
        (SamplerFact_alpha0 (dig H) sem v () out hr)
        (SamplerFact_alpha1 (dig H) sem v () out hr)
        (SamplerFact_rho (dig H) sem v () out hr)
    change preparedFinish (dig H) sem v out = .ok (.Ok p,g) at h
    rw [hp] at h
    have e := Prod.mk.inj (Result.ok_injective h)
    have ep : p' = p := core.result.Result.Ok.inj e.1
    subst p'
    refine ⟨out,hr,eg,ek,cc,?_⟩
    rw [eg,ek]
    exact ec

#print axioms prepared_new_claim_value
end AspisRefine.Messages
end
