import AspisPrivacyCertificate63_69ai

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Pure designated-window calculation. Public validity is the only ADDED
input; neither a read nor selection nor a probability law is assumed. -/
theorem precommit_nonce_window69 (pub : AspisRR.Public) (variant : Fin 256) (digest nonce : State)
    (guard_added : sourcePublicCheck pub = true) :
    nonce ∈ windows56 pub.pubBytes.length (ExtraFrame.precommit pub.pubBytes variant digest nonce).address := by
  rw [windows56_frame pub guard_added (.precommit pub.pubBytes variant digest nonce) rfl]
  change nonce ∈ [nonce]
  exact List.mem_singleton_self nonce

#print axioms precommit_nonce_window69
end PTOP.AspisPrivacyCertificate62
