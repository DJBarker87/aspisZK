import AspisPrivacyCertificate63_69hx
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Pure residual for impossible paired constructor sites. -/
theorem conjunction_false69 (p : Prop) (pair_added : p ∧ False) : False := pair_added.2

/-- Within one original run, matching seed-point labels force matching
literal source addresses. ADDED label and seed-site tests are local pure
facts. Actual reached/material receipts determine the source entry. -/
theorem prelude_seed_label_address69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (p q : PreludePoint36s H s store)
    (seed_added : (preludePointSite36s p).2 = .maskSeed ∨
      (preludePointSite36s p).2 = .sourceSeed ∨ (preludePointSite36s p).2 = .dSeed)
    (site_added : preludePointSite36s p = preludePointSite36s q) :
    (preludePointFrame36s p).address = (preludePointFrame36s q).address := by
  cases p <;> cases q <;>
    simp only [preludePointSite36s,Prod.mk.injEq,reduceCtorEq,or_false,false_or] at seed_added site_added
  all_goals try exact False.elim (conjunction_false69 _ site_added)
  case maskSeed.maskSeed left right =>
    have entry_added := source_entry_at_unique69 H s store left right site_added.1
    cases entry_added
    rfl
  case sourceSeed.sourceSeed left right =>
    have entry_added := source_entry_at_unique69 H s store left right site_added.1
    cases entry_added
    rfl
  case dSeed.dSeed left right =>
    have entry_added := source_d_entry_at_unique69 H s store left right site_added.1
    cases entry_added
    rfl
#print axioms conjunction_false69
#print axioms prelude_seed_label_address69
end PTOP.AspisPrivacyCertificate62
