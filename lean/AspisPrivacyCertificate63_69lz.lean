import AspisPrivacyCertificate63_69ly
import AspisPrivacyCertificate63_70lo
import AspisPrivacyCertificate63_69hf
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Native compatibility on the unchanged Good/class/raw-overlap domain.
The exact exposure supplier is applied without an added construction premise. -/
theorem common_compatible69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) :
    GoodCompatible65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0) := by
  apply (common_compatible_native_use_iff69 s0 store publish0 guard_added precheck_added c2width_added).mpr
  intro x u v gu gv cl overlap i producer
  have exposure := native_stability_exposure70 s0 store publish0
    guard_added c2width_added x u v gu gv cl overlap
  exact native_hidden_use_pair_of_exposure69 s0 store publish0 x u v
    guard_added precheck_added c2width_added gu gv cl overlap exposure i producer

/-- Global stable extension attached to the unchanged common inventory on Good. -/
theorem stableGood69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) :
    StableGood65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)) :=
  stableGood_of_compatible65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
    (common_compatible69 s0 store publish0 guard_added precheck_added c2width_added)

#print axioms common_compatible69
#print axioms stableGood69
end PTOP.AspisPrivacyCertificate62
