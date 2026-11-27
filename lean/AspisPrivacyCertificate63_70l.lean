import AspisPrivacyCertificate63_70k

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Squeeze answers are decoded by the sampler rather than embedded as
whole State operands, so their producer kind is unclassified. -/
theorem squeeze_kind70 (P : Nat) (width_added : P % 4 = 0) (s : State) :
    wholeKind35 (kindOf35 P (challengeInput s)) = none := by
  rw [kindOf_eq35 P (challengeInput s) .squeeze width_added (squeeze_shape35 P s)]
  rfl

#print axioms squeeze_kind70
end PTOP.AspisPrivacyCertificate62
