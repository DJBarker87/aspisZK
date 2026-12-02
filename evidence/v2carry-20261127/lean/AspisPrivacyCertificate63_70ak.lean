import AspisPrivacyCertificate63_70ai

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- Seed-source answers cannot alias tree digests on the original source-safe
run. The finite kind core is independent of any native execution. -/
theorem forest_seed_kind_ne70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : ForestPoint36s H s store domain) (kind : Kind35)
    (kind_added : kind = .maskSeed ∨ kind = .sourceSeed ∨ kind = .dSeed) :
    kind ≠ forestPointKind36s p := by
  rcases kind_added with rfl | rfl | rfl <;>
    unfold forestPointKind36s <;> split_ifs <;> cases p.source.tree <;> decide

/-- ADDED facts identify the native whole-domain seed address, its original
shape and source safety. No seed/tree answer inequality is assumed. -/
theorem forest_seed_answer_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (b : Bytes) (domain_added : b ∈ sourceWhole35 s store cut u sigma)
    (kind : Kind35) (kind_added : kind = .maskSeed ∨ kind = .sourceSeed ∨ kind = .dSeed)
    (shape_added : Shape35 s.publicInput.pubBytes.length kind b) :
    sourceHash35 s store cut u sigma b ≠ sourceHash35 s store cut u sigma (forestPointAddress36s p) := by
  intro equal_added
  have addresses_added := source_injective35 s store cut u sigma guard_added safe_added domain_added
    (p.source.reads.2 p.level p.levelBound p.index p.indexBound) equal_added
  exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 _ _ _ _ shape_added
    (forest_point_shape36s _ s store _ p) (forest_seed_kind_ne70 p kind kind_added) addresses_added

#print axioms forest_seed_kind_ne70
#print axioms forest_seed_answer_ne70
end PTOP.AspisPrivacyCertificate62
