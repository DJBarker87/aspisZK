import SatCloseFinal
import SatEpsFinal

/-! Plug check: privacy_one_spend_final_eps applied to the real payment's values,
with every hypothesis supplied from privacy_one_spend_inhabited. The kernel thus
checks that the twenty displayed statements are exactly the target's premises
at these values. Heavy definitions stay irreducible, as in SatEpsFinal. -/
noncomputable section
namespace PTOP.Satisfier.Payment
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeFinal52P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
attribute [local irreducible] PTOP.AspisPrivacyCertificate62.baselineInput62
  PTOP.AspisPrivacyCertificate62.nativeG063 Finset.sum PTOP.AspisPrivacyCertificate51P.mass
  PTOP.AspisPrivacyCertificate51P.weightK51 Fintype.card Finset.univ
  PTOP.Satisfier.Payment.call PTOP.Satisfier.Payment.pre PTOP.Satisfier.Payment.semanticPublic
  PTOP.Satisfier.Native.g

theorem privacy_one_spend_plugs (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    {R : Type} {Q1 Q2 : Nat}
    (d : PTOP.PrivacyGame.Chain.TwoPhase
      ↥(PTOP.AspisPrivacyCertificate57cP.AD57 call initialStore) AspisV8R19.SourceDuplexStep.State
      (PTOP.AspisPrivacyCertificate62.Obs62 call initialStore (fun _ => ())) R Q1 Q2)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) : True := by
  have H := privacy_one_spend_inhabited platform std trailing
  have _ := PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps PTOP.Satisfier.Native.pivot
    PTOP.Satisfier.Native.g PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.ext PTOP.Satisfier.tower
    pre 0 .privateTransfer terminal PTOP.Satisfier.allocateWeights PTOP.Satisfier.allocateEvaluation
    data publicInput initialHistory PTOP.Satisfier.Native.domain PTOP.Satisfier.Native.queryPoint
    PTOP.Satisfier.Native.foldPoint earlyGuard traceGuard guard4
    H.1.1.1.1.1.1 PTOP.Satisfier.Native.code H.1.1.1.1.1.2.1 H.1.1.1.1.1.2.2.1 initialStore call
    H.1.1.1.1.2 (fun _ => ()) H.1.1.1.1.1.2.2.2.1 H.1.1.1.1.1.2.2.2.2.1 H.1.1.1.1.1.2.2.2.2.2.1
    H.1.1.1.1.1.2.2.2.2.2.2.1 H.1.1.1.1.1.2.2.2.2.2.2.2.1 H.1.1.1.2 H.2.1
    H.1.1.1.1.1.2.2.2.2.2.2.2.2.1 H.1.2 H.1.1.2 H.2.2
    H.1.1.1.1.1.2.2.2.2.2.2.2.2.2.1 H.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.1
    H.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1 H.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    d PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu H.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2 epsPole hEps
  trivial

#print axioms privacy_one_spend_plugs
end PTOP.Satisfier.Payment
end
