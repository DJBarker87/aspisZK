import AspisPrivacyCertificate63_69bd

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Native reservation rejection after successful entropy, isolated from
whole-call or class transport. ADDED facts name the two actual decisions. -/
theorem entropy_reservation_rejected69 (H : Hash) (d : AttemptData) (pub : AspisRR.Public)
    (sec : Secrets) (entropy_added : getSecrets d.coins d.available = .ok sec)
    (reserved_added : reserve (PTOP.ComposeObligations26P.preludeContext26 H ⟨pub,d.variant⟩ sec).digest
      sec.nonce d.store = none) :
    (eval H (preludeProgram14m d pub)).2.outcome = .Rejected .reservation := by
  rw [preludeProgram14m,preludeCode_eval]
  unfold prelude
  rw [entropy_added]
  dsimp only
  change reserve (answer H (.statement pub.pubBytes)) sec.nonce d.store = none at reserved_added
  rw [reserved_added]
  rfl

#print axioms entropy_reservation_rejected69
end PTOP.AspisPrivacyCertificate62
