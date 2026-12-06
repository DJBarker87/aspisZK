import SatStoreInhabited
import SatEpsFinal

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

def real_payment_privacy_any_store (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (history : AspisRR.History) (store : PVSim.Prelude.Store)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : PTOP.PrivacyGame.Chain.TwoPhase
      ↥(PTOP.AspisPrivacyCertificate57cP.AD57 (callAt history store) store) AspisV8R19.SourceDuplexStep.State
      (PTOP.AspisPrivacyCertificate62.Obs62 (callAt history store) store publish0) R Q1 Q2)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) :=
  PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps PTOP.Satisfier.Native.pivot
    PTOP.Satisfier.Native.g PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.ext PTOP.Satisfier.tower
    pre 9 .privateTransfer terminal PTOP.Satisfier.allocateWeights PTOP.Satisfier.allocateEvaluation
    data publicInput history PTOP.Satisfier.Native.domain PTOP.Satisfier.Native.queryPoint
    PTOP.Satisfier.Native.foldPoint earlyGuard traceGuard guard4
    (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.1 PTOP.Satisfier.Native.code (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.1 (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.1 store (callAt history store)
    (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.2 publish0 (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.2.1 (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.2.2.1 (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.2.2.2.1
    (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.2.2.2.2.1 (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.2.2.2.2.2.1 (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.2.1 (privacy_one_spend_any_store_inhabited platform std trailing history store).2.1
    (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.2.2.2.2.2.2.1 (privacy_one_spend_any_store_inhabited platform std trailing history store).1.2 (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.2.2 (privacy_one_spend_any_store_inhabited platform std trailing history store).2.2
    (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.2.2.2.2.2.2.2.1 (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.2.2.2.2.2.2.2.2.1
    (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1 (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    d PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu (privacy_one_spend_any_store_inhabited platform std trailing history store).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2 epsPole hEps

#print real_payment_privacy_any_store
#print axioms real_payment_privacy_any_store
end PTOP.Satisfier.Payment
end
