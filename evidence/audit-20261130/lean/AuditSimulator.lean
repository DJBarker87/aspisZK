import SatCloseFinal
import SatEpsFinal
import SatEpsBound

/-! The one-payment privacy bound at the real payment, as a compiled declaration
whose type is the conclusion of privacy_one_spend_final_eps at the payment's
values with epsPole := 0. The type is inferred from the application (no second
elaboration of the statement); the audit file prints it. Heavy definitions stay
irreducible exactly as in SatClosePlug, whose application this repeats. -/
noncomputable section
namespace PTOP.Satisfier.Payment
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeFinal52P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
attribute [local irreducible] PTOP.AspisPrivacyCertificate62.baselineInput62
  PTOP.AspisPrivacyCertificate62.nativeG063
  PTOP.Satisfier.Payment.call PTOP.Satisfier.Payment.pre PTOP.Satisfier.Payment.semanticPublic
  PTOP.Satisfier.Native.g

def audit_payment_any_publication {Pi : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi) (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    {R : Type} {Q1 Q2 : Nat}
    (d : PTOP.PrivacyGame.Chain.TwoPhase
      ↥(PTOP.AspisPrivacyCertificate57cP.AD57 call initialStore) AspisV8R19.SourceDuplexStep.State
      (PTOP.AspisPrivacyCertificate62.Obs62 call initialStore publish0) R Q1 Q2) :=
  PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps PTOP.Satisfier.Native.pivot
    PTOP.Satisfier.Native.g PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.ext PTOP.Satisfier.tower
    pre 0 .privateTransfer terminal PTOP.Satisfier.allocateWeights PTOP.Satisfier.allocateEvaluation
    data publicInput initialHistory PTOP.Satisfier.Native.domain PTOP.Satisfier.Native.queryPoint
    PTOP.Satisfier.Native.foldPoint earlyGuard traceGuard guard4
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.1 PTOP.Satisfier.Native.code (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.1 initialStore call
    (privacy_one_spend_inhabited platform std trailing).1.1.1.2 publish0 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.1
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.2.1 (privacy_one_spend_inhabited platform std trailing).2.1
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.2 (privacy_one_spend_inhabited platform std trailing).1.1.2.2 (privacy_one_spend_inhabited platform std trailing).2.2
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.1
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    d PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2 0 le_rfl

#print axioms audit_payment_any_publication
end PTOP.Satisfier.Payment
end

#check @PTOP.AspisPrivacyCertificate62.baselineInput62
#check @PTOP.ComposeStaged32P.attemptLaw32
#check @PTOP.ComposeInstance42P.env42
#check @PTOP.Satisfier.Payment.audit_payment_any_publication
