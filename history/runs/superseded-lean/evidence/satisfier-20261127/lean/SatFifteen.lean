import SatCall

noncomputable section
namespace PTOP.Satisfier
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeFinal52P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Fifteen exact target premises, including the fixed native call adapter. -/
theorem real_payment_fifteen :
  (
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
    KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 walletMu 190 walletNu) ∧
  Payment.call = I52 Native.pivot Native.g base paymentLayout words tower ext Payment.pre 0 .privateTransfer
    Payment.terminal Payment.data Payment.publicInput Payment.initialHistory
    Native.domain Native.queryPoint Native.foldPoint Payment.earlyGuard Payment.traceGuard Payment.guard4
    allocateWeights allocateEvaluation :=
  ⟨real_payment_fourteen, Payment.instance_binding⟩

#print axioms real_payment_fifteen
end PTOP.Satisfier
end
