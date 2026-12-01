import V1PublicView
import AuditControls
import AuditRetryHeadline

noncomputable section
open Classical
set_option pp.fullNames true
namespace V1Close
open PVSim.Causal PVSim.Prelude

/-- A single protocol uses one guard function for the entire witness family. -/
def GuardBinding (fixed candidate : List Q4 → Bool) : Prop := candidate = fixed

/-- A single protocol uses one publication function for the entire family. -/
def PublicationBinding {Pi : Type} (fixed candidate : Publication → Pi) : Prop := candidate = fixed

theorem audit_guard_control_rejected (fixed : List Q4 → Bool) :
    ¬ (GuardBinding fixed (PTOP.Satisfier.Payment.auditEarly false) ∧
       GuardBinding fixed (PTOP.Satisfier.Payment.auditEarly true)) := by
  rintro ⟨h0,h1⟩
  exact PTOP.Satisfier.Payment.secret_guard_differs
    (congrFun (h0.trans h1.symm) [])

theorem audit_publication_control_rejected (fixed : Publication → Bool) :
    ¬ (PublicationBinding fixed (PrivacyAudit.leakPublish false) ∧
       PublicationBinding fixed (PrivacyAudit.leakPublish true)) := by
  rintro ⟨h0,h1⟩
  have h := congrFun (h0.trans h1.symm) (⟨(0,0,0),[],[],[]⟩ : Publication)
  exact Bool.false_ne_true h

/-- Equal PublicView alone does not reject a secret-capturing callback; the
fixed protocol constraint is indispensable. -/
theorem equal_view_does_not_fix_guard {C D : Type} (s : CallInputs21 C D) (store : Store)
    (c : PTOP.ComposeStaged32P.ControlChallenges32) :
    pubView (secretGuardCall s false) store = pubView (secretGuardCall s true) store ∧
    (PTOP.ComposeStaged32P.sourceGates32 (secretGuardCall s false)).extraMask9 c ≠
      (PTOP.ComposeStaged32P.sourceGates32 (secretGuardCall s true)).extraMask9 c :=
  ⟨rfl, source_gate_distinguishes s c⟩

#print axioms audit_guard_control_rejected
#print axioms audit_publication_control_rejected
#print axioms equal_view_does_not_fix_guard
end V1Close
