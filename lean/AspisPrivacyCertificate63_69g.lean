import AspisPrivacyCertificate63_69f

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The common candidate is fixed to the tagged, fill-closed provenance
inventory. Tagging avoids coin/answer coincidence selection; closure permits
all root/salt fills of the same attempt. This is a definition, not a row. -/
def commonInventory69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) :
    (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57 :=
  taggedClosedInventory65 s0 store publish0

/-- The same inventory supplies the hidden address-window cover on exactly
Dc67. The two retained ADDED inputs are public validity and C2 width. -/
theorem cover_distinct69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128) :
    SelectedCoverGood65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0) :=
  selectedCoverGood_taggedClosed65 s0 store publish0 Dc67 guard_added c2width_added

/-- Consumption is inherited for selected tape producers. It is recorded
as a property of this candidate, not an extra HitInterface68 field. -/
theorem common_consumed69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (j : Nat)
    (selected_added : j ∈ selectedSlots63 (commonInventory69 s0 store publish0) x u) :
    tapeConsumed64 s0 store publish0 x u j :=
  taggedClosed_consumed65 s0 store publish0 x u j selected_added

#print axioms cover_distinct69
#print axioms common_consumed69
end PTOP.AspisPrivacyCertificate62
