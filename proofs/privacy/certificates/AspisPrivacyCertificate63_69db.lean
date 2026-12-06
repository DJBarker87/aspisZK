import AspisPrivacyCertificate63_69cx

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Prelude sampler sites have an unclassified answer kind. ADDED site
fact is structural, with no oracle-answer or Good condition. -/
theorem prelude_stream_kind69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p : PreludePoint36s H s store)
    (site_added : (∃ j, (preludePointSite36s p).2 = .maskBlock j) ∨
      (∃ j, (preludePointSite36s p).2 = .dBlock j)) :
    wholeKind35 (preludePointKind36s p) = none := by
  cases p <;> simp_all [preludePointSite36s,preludePointKind36s,wholeKind35]

/-- Native mask/source block tags are never pool-binding or statement sites.
ADDED block fact identifies the two original sampler blocks. -/
theorem stream_block_site69 (block : Block33) (j : Nat)
    (block_added : block = .maskStream ∨ block = .dStream) :
    ((∃ i, site33 block j = .maskBlock i) ∨ (∃ i, site33 block j = .dBlock i)) ∧
      site33 block j ≠ .poolBinding ∧ site33 block j ≠ .statement := by
  rcases block_added with rfl | rfl <;> simp [site33]

#print axioms prelude_stream_kind69
#print axioms stream_block_site69
end PTOP.AspisPrivacyCertificate62
