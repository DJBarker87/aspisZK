import SatBoundReal
import SatEpsBound

/-! One-line corollary at the real payment: the bound of real_payment_privacy is at
most (Q1 + Q2 + 1) / 2^100, by privacy_one_spend_eps_100 with epsPole = 0. The
type is inferred; heavy definitions stay irreducible as in SatBoundReal. -/
noncomputable section
namespace PTOP.Satisfier.Payment
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.defProp false
attribute [local irreducible] PTOP.AspisPrivacyCertificate62.baselineInput62
  PTOP.AspisPrivacyCertificate62.nativeG063
  PTOP.Satisfier.Payment.call PTOP.Satisfier.Payment.pre PTOP.Satisfier.Payment.semanticPublic
  PTOP.Satisfier.Native.g

def real_payment_privacy_100 (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    {R : Type} {Q1 Q2 : Nat}
    (d : PTOP.PrivacyGame.Chain.TwoPhase
      ↥(PTOP.AspisPrivacyCertificate57cP.AD57 call initialStore) AspisV8R19.SourceDuplexStep.State
      (PTOP.AspisPrivacyCertificate62.Obs62 call initialStore (fun _ => ())) R Q1 Q2) :=
  le_trans (real_payment_privacy platform std trailing d)
    (PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100 Q1 Q2 0 (by norm_num))

#print axioms real_payment_privacy_100
end PTOP.Satisfier.Payment
end
