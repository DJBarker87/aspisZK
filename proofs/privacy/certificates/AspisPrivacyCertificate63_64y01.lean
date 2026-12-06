import AspisPrivacyCertificate63_64y0

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal
open AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The common finite-table anchor is the literal shared statement answer. -/
theorem sharedHash_anchor64 {C D : Type} (s0 : CallInputs21 C D) (store : PVSim.Prelude.Store)
    (x : ↥(AD57 s0 store) → State) :
    sharedHash62 s0 store x s0.publicInput.pubBytes = x (anchor57 s0 store) := by
  apply congrArg x
  apply Subtype.ext
  exact enc57_val s0 store s0.publicInput.pubBytes (pub_mem57 s0 store)

#print axioms sharedHash_anchor64
end PTOP.AspisPrivacyCertificate62
