import AspisPrivacyCertificate63_69db

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The byte classifier at a prelude sampler point is unclassified. All
shape suppliers are applied; ADDED facts are validity and its sampler site. -/
theorem prelude_stream_shape69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (guard_added : sourcePublicCheck s.publicInput = true) (p : PreludePoint36s H s store)
    (site_added : (∃ j, (preludePointSite36s p).2 = PTOP.ComposeFactor33P.Site33.maskBlock j) ∨
      (∃ j, (preludePointSite36s p).2 = .dBlock j)) :
    wholeKind35 (kindOf35 s.publicInput.pubBytes.length (preludePointFrame36s p).address) = none := by
  rw [kindOf_eq35 _ _ _ (public_guard35 s.publicInput guard_added).1
    (prelude_point_shape36s H s store guard_added p)]
  exact prelude_stream_kind69 H s store p site_added

#print axioms prelude_stream_shape69
end PTOP.AspisPrivacyCertificate62
