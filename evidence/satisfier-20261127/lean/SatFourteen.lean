import SatPaymentShape

noncomputable section
namespace PTOP.Satisfier
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Fourteen exact target hypotheses at the native public record and retained
payment witness. The six arithmetic/instance obligations remain separate. -/
theorem real_payment_fourteen :
    PTOP.TraceReadsP.TerminalShape Native.pivot Native.g ∧
    PTOP.ComposeFinal53.FamilyInactiveFacts Native.pivot Native.g.inactive Native.code ∧
    Native.code.card = 810 ∧
    PVSim.Causal.sourcePublicCheck Payment.publicInput = true ∧
    (∀ x, Native.g.w 26 x = 0) ∧
    Payment.pre ∈ PTOP.TypedSpecPivot.typedColumns base ∧
    PTOP.ComposeFinal52P.GeoPoint52 Native.g base Native.queryPoint ∧
    PTOP.ComposeFinal52P.ChartPoint52 Native.domain Native.queryPoint ∧
    Function.Injective Native.g.nodes ∧
    (∀ (ready : PVSim.Causal.Ready21) i,
      (padding23 Native.pivot Native.g base paymentLayout words tower
        (canonicalRep22 base words tower) ready).active i = true →
      canonicalRep22 base words tower
        ((padding23 Native.pivot Native.g base paymentLayout words tower
          (canonicalRep22 base words tower) ready).values i) = 0) ∧
    (∀ ready : PVSim.Causal.Ready21,
      (∑ i, canonicalRep22 base words tower
        ((padding23 Native.pivot Native.g base paymentLayout words tower
          (canonicalRep22 base words tower) ready).values i)) = 0) ∧
    (∀ m k, allocateWeights m k = true) ∧
    (∀ q, allocateEvaluation q = true) ∧
    KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 walletMu 190 walletNu :=
  ⟨Native.terminal_shape, Native.family, Native.code_card, Payment.guard,
    Native.w26, Payment.hpre, Native.native_geometry, Native.native_chart,
    Native.native_nodes, real_payment_padding.1, real_payment_padding.2,
    weights_total, evaluation_total, wallet_product⟩

#print axioms real_payment_fourteen
end PTOP.Satisfier
end
