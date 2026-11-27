import SatSeventeen
import SatFifteen
import SatPaymentDegree
import SatPaymentHelper

noncomputable section
namespace PTOP.Satisfier.Payment
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeFinal52P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.ComposeInstance42P PTOP.SpecAttemptPivot
open PVSim.Causal PTOP.EarlyRows
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Eighteen exact target hypotheses simultaneously at the unchanged real
payment. Universal validity and material cube remain open. -/
theorem real_payment_eighteen :
  ((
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
    allocateWeights allocateEvaluation) ∧
  ( ∀ pc : (↥(PTOP.AspisPrivacyCertificate57cP.AD57 call initialStore) →
      AspisV8R19.SourceDuplexStep.State) × PTOP.AspisPrivacyCertificate50P.PC50, ∀ c,
    PTOP.TypedSpecPivot.specPassT Native.pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g))
      (issued42 Native.g rep ext Native.queryPoint Native.foldPoint
        (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2) initialStore c)
      (PTOP.ConcreteSources2Pivot.bTyped Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g)) →
    terminalDegree terminal (issued42 Native.g rep ext Native.queryPoint Native.foldPoint
      (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2) initialStore c)) ∧
  ( ∀ (mat : Material4) (alpha : Fin 10 → F),
    Degree27 10 alpha (oracle23 Native.g rep terminal
      (arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep
        pre 0 .privateTransfer (restrictMaterial21 mat))))) ∧
  (∀ lambda chi, helperClear23 pre 0 .privateTransfer lambda chi →
    ∑ r, PTOP.TraceValidityP.helperR pre 0 .privateTransfer lambda chi r = 0) :=
  ⟨real_payment_seventeen,PTOP.Satisfier.CopyReadback.helper_balance⟩

#print axioms real_payment_eighteen
end PTOP.Satisfier.Payment
end
