import AspisPreparedSamplerFacts

noncomputable section
namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisWideTower

/-- The Round 2 consumer with all five canonicality premises discharged. -/
theorem prepared_new_refines_canonical (H : Oracle) (sem : r1_semantic.Verified Unit)
    (hsem : CanonSem sem) (v : verifier.View) (ys : Fin 29 → WideExact)
    (hlen : 928 ≤ v.y1.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk v.y1 l.val)) = some (ys l))
    (hinactive : CanonE v.inactive)
    (scratch : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    (do let r ← verifier.Prepared.new (dig H) sem v () scratch; preparedObserve r) =
      (do let r ← preparedSamples (dig H) sem v ()
          .ok (match r with | .Err e => .Err e | .Ok s => .Ok (preparedModelValue sem v ys s))) := by
  exact prepared_new_refines H sem hsem v ys hlen hbytes hinactive
    (SamplerFact_gamma (dig H) sem v ()) (SamplerFact_kappa (dig H) sem v ())
    (SamplerFact_alpha0 (dig H) sem v ()) (SamplerFact_alpha1 (dig H) sem v ())
    (SamplerFact_rho (dig H) sem v ()) scratch

#print axioms prepared_new_refines_canonical
end AspisRefine.Relation
