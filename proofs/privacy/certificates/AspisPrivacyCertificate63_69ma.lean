import AspisPrivacyCertificate63_69lz
import AspisPrivacyCertificate63_69g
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
/-- The native Hit interface, with all three construction fields supplied.
Only original fixed-input guard, precheck and width hypotheses remain. -/
theorem interface69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) :
    HitInterface68 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)) := by
  exact ⟨stableGood69 s0 store publish0 guard_added precheck_added c2width_added,
    cover_distinct69 s0 store publish0 guard_added c2width_added,
    native_cellOutputGood70 s0 store publish0 guard_added c2width_added⟩

#print axioms interface69
end PTOP.AspisPrivacyCertificate62
