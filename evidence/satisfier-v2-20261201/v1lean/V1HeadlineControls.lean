import V1PrivacyHeadlines
import V1PinnedPayment
import V1FullPublicSupport
import V1FixedControls

noncomputable section
open Classical
namespace V1Close
open PVSim.Causal
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.Satisfier PTOP.Satisfier.Payment

/-- The same guard/call pair admitted by the old audit headline. -/
def guardControlRecord (secret : Bool) : AspisData Native.pivot F E :=
  { PinnedPayment.record with earlyGuard := auditEarly secret, s := auditCall secret }

/-- This is precisely the fixed-protocol premise of the new two-witness
headline, instantiated at the two accepted old guard controls. -/
theorem headline_guard_control_rejected :
    ¬ (protocolOf (guardControlRecord false) = PinnedPayment.protocol ∧
       protocolOf (guardControlRecord true) = PinnedPayment.protocol) := by
  rintro ⟨h0,h1⟩
  apply audit_guard_control_rejected PinnedPayment.protocol.earlyGuard
  exact ⟨congrArg PublicProtocol.earlyGuard h0,congrArg PublicProtocol.earlyGuard h1⟩

/-- Even after arbitrary common observer postprocessing, the full pinned
publication cannot instantiate both secret-dependent audit publishers. The
new instance has one fixed full publisher, with no witness-specific callback. -/
theorem headline_publication_control_rejected
    (post : PublicFullPublication PinnedPayment.protocol
      (pubView PinnedPayment.record.s PinnedPayment.record.store) → Bool) :
    ¬ (PublicationBinding
        (fun p => post (publicFullPublish PinnedPayment.protocol
          (pubView PinnedPayment.record.s PinnedPayment.record.store) p)) (PrivacyAudit.leakPublish false) ∧
       PublicationBinding
        (fun p => post (publicFullPublish PinnedPayment.protocol
          (pubView PinnedPayment.record.s PinnedPayment.record.store) p)) (PrivacyAudit.leakPublish true)) :=
  audit_publication_control_rejected _

#print axioms headline_guard_control_rejected
#print axioms headline_publication_control_rejected
end V1Close
end
