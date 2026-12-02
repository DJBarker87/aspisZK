import SatCloseTargets
import SatCloseDigest
import SatClosePoseidon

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

theorem payment_bank (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains) :
    PTOP.Satisfier.Close.PaymentBank PTOP.Satisfier.Close.bankCompilation :=
  ⟨PTOP.Satisfier.Close.bank_cells, ⟨PTOP.Satisfier.Close.nz_fact std, PTOP.Satisfier.Close.sched_fact,
    PTOP.Satisfier.Close.path_fact, PTOP.Satisfier.Close.cons_fact, PTOP.Satisfier.Close.partial_fact, PTOP.Satisfier.Close.range_fact,
    PTOP.Satisfier.Close.occ_fact, PTOP.Satisfier.Close.asset_fact, PTOP.Satisfier.Close.digest_fact platform,
    rfl, PTOP.Satisfier.Close.poseidon_fact⟩⟩

/-- All twenty hypotheses of privacy_one_spend_final_eps (besides the free
observer data, epsPole and hEps) at the unchanged real payment: the eighteen of
real_payment_eighteen, H1 `valid` and H2 `material_cube_clear_added`, in the
displayed target forms. Retained: PlatformWord64, StdRangeInclusiveContains,
StdU16TrailingZerosAdopted16Nov. -/
theorem privacy_one_spend_inhabited (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov) :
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
  Payment.call = I52 Native.pivot Native.g base paymentLayout words tower ext Payment.pre 9 .privateTransfer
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
        pre 9 .privateTransfer (restrictMaterial21 mat))))) ∧
  (∀ lambda chi, helperClear23 pre 9 .privateTransfer lambda chi →
    ∑ r, PTOP.TraceValidityP.helperR pre 9 .privateTransfer lambda chi r = 0)) ∧
  ( ∀ pc : (↥(PTOP.AspisPrivacyCertificate57cP.AD57 call initialStore) →
      AspisV8R19.SourceDuplexStep.State) × PTOP.AspisPrivacyCertificate50P.PC50,
    PTOP.ComposeFinalW.validCov Native.pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g))
      terminal
      (PTOP.ConcreteSources2Pivot.bTyped Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g))
      (issued42 Native.g rep ext Native.queryPoint Native.foldPoint
        (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2) initialStore)
      (PTOP.ComposeStopV.CovPrefix37 (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2) initialStore)
      (fun tc => ¬ PTOP.ComposeStop45P.poleTC45 (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2)
        initialStore rep pre 9 .privateTransfer tc)
      (PTOP.ComposeInstance42P.W42 Native.pivot Native.g rep ext pre 9 .privateTransfer
        Native.queryPoint Native.foldPoint (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2)
        initialStore)) ∧
  ( ∀ mat : Material4,
    let z := arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep
      pre 9 .privateTransfer (restrictMaterial21 mat)
    helperClear23 pre 9 .privateTransfer (rep z.2.lambda) (rep z.2.chi) →
    row14 Native.g.w (PTOP.LateRowsPivot.extraCoefficients Native.g.order Native.g.first) z.1 =
      cube 10 (oracle23 Native.g rep terminal z)) :=
  ⟨real_payment_eighteen,
    PTOP.Satisfier.Close.valid_of_bank platform std trailing _ (payment_bank platform std),
    PTOP.Satisfier.Close.material_cube_clear_of_bank platform std trailing _ (payment_bank platform std)⟩

#print axioms payment_bank
#print axioms privacy_one_spend_inhabited
end PTOP.Satisfier.Payment
end
