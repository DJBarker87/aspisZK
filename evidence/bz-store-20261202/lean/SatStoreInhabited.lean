import AspisStoreUniform
import V1PinnedPayment
import SatPaymentDegree

noncomputable section
namespace PTOP.Satisfier.Payment
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeFinal52P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.ComposeInstance42P PTOP.SpecAttemptPivot
open PVSim.Causal PTOP.EarlyRows
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

attribute [local irreducible] PTOP.Satisfier.Native.g Payment.pre Payment.semanticPublic Payment.call
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis

/-- Arbitrary nonce ledger and history, with the exported payment unchanged. -/
abbrev recordAt (history : AspisRR.History) (store : PVSim.Prelude.Store) :=
  atWalletState V1Close.PinnedPayment.record history store

abbrev callAt (history : AspisRR.History) (store : PVSim.Prelude.Store) :=
  (recordAt history store).s

theorem original_any_wallet (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (history : AspisRR.History) (store : PVSim.Prelude.Store) :
    OriginalHypotheses (recordAt history store) :=
  original_any_store V1Close.PinnedPayment.record
    (V1Close.PinnedPayment.original_hypotheses platform std trailing) history store
    (fun s st c => issued_degree s st c)
    (fun s st => PTOP.Satisfier.Close.valid_general platform std trailing _ (payment_bank platform std)
      Native.pivot Native.g Native.terminal_shape PTOP.Satisfier.Close.native_shift_on10
      rep ext Native.queryPoint Native.foldPoint s st)

theorem statement_any_wallet (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (history : AspisRR.History) (store : PVSim.Prelude.Store) :
    StatementHypotheses (recordAt history store) 0 :=
  original_to_statement _ (original_any_wallet platform std trailing history store) 0 le_rfl

theorem privacy_one_spend_any_store_inhabited (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (history : AspisRR.History) (store : PVSim.Prelude.Store) :
  (((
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
  (callAt history store) = I52 Native.pivot Native.g base paymentLayout words tower ext Payment.pre 9 .privateTransfer
    Payment.terminal Payment.data Payment.publicInput history
    Native.domain Native.queryPoint Native.foldPoint Payment.earlyGuard Payment.traceGuard Payment.guard4
    allocateWeights allocateEvaluation) ∧
  ( ∀ pc : (↥(PTOP.AspisPrivacyCertificate57cP.AD57 (callAt history store) store) →
      AspisV8R19.SourceDuplexStep.State) × PTOP.AspisPrivacyCertificate50P.PC50, ∀ c,
    PTOP.TypedSpecPivot.specPassT Native.pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g))
      (issued42 Native.g rep ext Native.queryPoint Native.foldPoint
        (PTOP.AspisPrivacyCertificate50P.withCoins50 (callAt history store) pc.2) store c)
      (PTOP.ConcreteSources2Pivot.bTyped Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g)) →
    terminalDegree terminal (issued42 Native.g rep ext Native.queryPoint Native.foldPoint
      (PTOP.AspisPrivacyCertificate50P.withCoins50 (callAt history store) pc.2) store c)) ∧
  ( ∀ (mat : Material4) (alpha : Fin 10 → F),
    Degree27 10 alpha (oracle23 Native.g rep terminal
      (arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep
        pre 9 .privateTransfer (restrictMaterial21 mat))))) ∧
  (∀ lambda chi, helperClear23 pre 9 .privateTransfer lambda chi →
    ∑ r, PTOP.TraceValidityP.helperR pre 9 .privateTransfer lambda chi r = 0)) ∧
  ( ∀ pc : (↥(PTOP.AspisPrivacyCertificate57cP.AD57 (callAt history store) store) →
      AspisV8R19.SourceDuplexStep.State) × PTOP.AspisPrivacyCertificate50P.PC50,
    PTOP.ComposeFinalW.validCov Native.pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g))
      terminal
      (PTOP.ConcreteSources2Pivot.bTyped Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g))
      (issued42 Native.g rep ext Native.queryPoint Native.foldPoint
        (PTOP.AspisPrivacyCertificate50P.withCoins50 (callAt history store) pc.2) store)
      (PTOP.ComposeStopV.CovPrefix37 (PTOP.AspisPrivacyCertificate50P.withCoins50 (callAt history store) pc.2) store)
      (fun tc => ¬ PTOP.ComposeStop45P.poleTC45 (PTOP.AspisPrivacyCertificate50P.withCoins50 (callAt history store) pc.2)
        store rep pre 9 .privateTransfer tc)
      (PTOP.ComposeInstance42P.W42 Native.pivot Native.g rep ext pre 9 .privateTransfer
        Native.queryPoint Native.foldPoint (PTOP.AspisPrivacyCertificate50P.withCoins50 (callAt history store) pc.2)
        store)) ∧
  ( ∀ mat : Material4,
    let z := arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep
      pre 9 .privateTransfer (restrictMaterial21 mat)
    helperClear23 pre 9 .privateTransfer (rep z.2.lambda) (rep z.2.chi) →
    row14 Native.g.w (PTOP.LateRowsPivot.extraCoefficients Native.g.order Native.g.first) z.1 =
      cube 10 (oracle23 Native.g rep terminal z)) := by
  have H := privacy_one_spend_inhabited platform std trailing
  have A := original_any_wallet platform std trailing history store
  exact ⟨⟨⟨⟨H.1.1.1.1, A.instance_added⟩, A.degree, H.1.1.2.2⟩, H.1.2⟩,
    A.valid, H.2.2⟩

#print axioms original_any_wallet
#print axioms statement_any_wallet
#print axioms privacy_one_spend_any_store_inhabited
end PTOP.Satisfier.Payment
end
