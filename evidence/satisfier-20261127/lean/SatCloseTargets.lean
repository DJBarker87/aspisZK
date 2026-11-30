import SatClosePayment
import SatCubeEquation
import SatEpsFinal

/-! H2 (`material_cube_clear_added`) and H1 (`valid`) at the real payment, in the
exact displayed form of the eighteen-premise statement and the final target,
from the three retained rows and the bank bundle `PaymentBank cc`. -/
noncomputable section
namespace PTOP.Satisfier.Close
open Classical Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PVSim.Causal PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
open I3
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] PTOP.Satisfier.Native.g PTOP.Satisfier.Payment.pre
  PTOP.Satisfier.Payment.semanticPublic PTOP.Satisfier.Payment.call

/-- The payment geometry with the challenge replaced. -/
def withChallenge (ch : SemanticChallenges22 PTOP.Satisfier.F) :
    Public PTOP.Satisfier.F PTOP.Satisfier.E (SemanticChallenges22 PTOP.Satisfier.F) 10 64 22 :=
  { PTOP.Satisfier.Native.g with challenge := ch }

theorem withChallenge_shape (ch : SemanticChallenges22 PTOP.Satisfier.F) :
    PTOP.TraceReadsP.TerminalShape PTOP.Satisfier.Native.pivot (withChallenge ch) :=
  ⟨⟨⟨PTOP.Satisfier.Native.terminal_shape.toSelectedShape.toPublicShape.lastInactive⟩,
    PTOP.Satisfier.Native.terminal_shape.toSelectedShape.shiftedPoint⟩,
    PTOP.Satisfier.Native.terminal_shape.inactiveCopy⟩

/-- The payment boundary at the payment geometry for an arbitrary challenge
record; the challenge stays a variable so no material data is unfolded. -/
theorem boundary_at_challenge (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : StdU16TrailingZerosAdopted16Nov)
    (cc : I1.Compilation) (bank : PaymentBank cc) (ch : SemanticChallenges22 PTOP.Satisfier.F)
    (clear : helperClear23 PTOP.Satisfier.Payment.pre 0 .privateTransfer ch.lambda ch.chi) :
    ∀ a b, cube 10 (fun x => PTOP.Satisfier.Payment.terminal
      ((traceClaims (row25 (extraCoefficients PTOP.Satisfier.Native.g.order PTOP.Satisfier.Native.g.first)
        PTOP.Satisfier.Native.g.shift x
        (sourceColumns PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g.inactive
          (PTOP.ConcreteSources.aSource PTOP.Satisfier.base 10)
          (PTOP.ConcreteSources2Pivot.bSource2 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g
            PTOP.Satisfier.base (PTOP.TraceModelP.elig PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g)
            (PTOP.TraceModelP.depR PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g))
          (witnessAt23 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g PTOP.Satisfier.Payment.pre 0
            .privateTransfer ch.lambda ch.chi) a b))).1) x ch) = 0 :=
  payment_boundary platform std trailing PTOP.Satisfier.Native.pivot (withChallenge ch)
    (withChallenge_shape ch) PTOP.Satisfier.Native.family.pv_notin native_shift_on10 cc bank clear

/-- H2 for an arbitrary restricted material. -/
theorem material_cube_clear_m (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : StdU16TrailingZerosAdopted16Nov)
    (cc : I1.Compilation) (bank : PaymentBank cc) (m : Material21)
    (hclear : helperClear23 PTOP.Satisfier.Payment.pre 0 .privateTransfer
      (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower m.semantic.lambda)
      (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower m.semantic.chi)) :
    row14 PTOP.Satisfier.Native.g.w
      (extraCoefficients PTOP.Satisfier.Native.g.order PTOP.Satisfier.Native.g.first)
      (arithmeticColumns23 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g PTOP.Satisfier.base
        PTOP.Satisfier.paymentLayout PTOP.Satisfier.words PTOP.Satisfier.tower
        (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower)
        PTOP.Satisfier.Payment.pre 0 .privateTransfer m).1 =
      cube 10 (oracle23 PTOP.Satisfier.Native.g
        (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower)
        PTOP.Satisfier.Payment.terminal
        (arithmeticColumns23 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g PTOP.Satisfier.base
          PTOP.Satisfier.paymentLayout PTOP.Satisfier.words PTOP.Satisfier.tower
          (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower)
          PTOP.Satisfier.Payment.pre 0 .privateTransfer m)) := by
  have key := boundary_at_challenge platform std trailing cc bank
    (semanticChallenges22 (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower)
      m.semantic) hclear
    (readyPair23 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g PTOP.Satisfier.base
      PTOP.Satisfier.paymentLayout PTOP.Satisfier.words PTOP.Satisfier.tower m.ready).1
    (readyPair23 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g PTOP.Satisfier.base
      PTOP.Satisfier.paymentLayout PTOP.Satisfier.words PTOP.Satisfier.tower m.ready).2
  unfold oracle23
  rw [CubeEquation.oracle_cube]
  rw [show cube 10 (fun x => PTOP.Satisfier.Payment.terminal
      ((traceClaims (row25 (extraCoefficients PTOP.Satisfier.Native.g.order PTOP.Satisfier.Native.g.first)
        PTOP.Satisfier.Native.g.shift x
        (arithmeticColumns23 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g PTOP.Satisfier.base
          PTOP.Satisfier.paymentLayout PTOP.Satisfier.words PTOP.Satisfier.tower
          (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower)
          PTOP.Satisfier.Payment.pre 0 .privateTransfer m).1)).1) x
      (semanticChallenges22 (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower)
        (arithmeticColumns23 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g PTOP.Satisfier.base
          PTOP.Satisfier.paymentLayout PTOP.Satisfier.words PTOP.Satisfier.tower
          (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower)
          PTOP.Satisfier.Payment.pre 0 .privateTransfer m).2)) = 0 from key]
  rw [mul_zero, add_zero]

/-- H2 at the real payment: at every clear material, row14 equals the oracle cube. -/
theorem material_cube_clear_of_bank (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : StdU16TrailingZerosAdopted16Nov)
    (cc : I1.Compilation) (bank : PaymentBank cc) :
    ∀ mat : Material4,
    let z := arithmeticColumns23 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g PTOP.Satisfier.base
      PTOP.Satisfier.paymentLayout PTOP.Satisfier.words PTOP.Satisfier.tower
      (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower)
      PTOP.Satisfier.Payment.pre 0 .privateTransfer (restrictMaterial21 mat)
    helperClear23 PTOP.Satisfier.Payment.pre 0 .privateTransfer
      (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower z.2.lambda)
      (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower z.2.chi) →
    row14 PTOP.Satisfier.Native.g.w
      (extraCoefficients PTOP.Satisfier.Native.g.order PTOP.Satisfier.Native.g.first) z.1 =
      cube 10 (oracle23 PTOP.Satisfier.Native.g
        (canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower)
        PTOP.Satisfier.Payment.terminal z) := by
  intro mat _ hclear
  exact material_cube_clear_m platform std trailing cc bank (restrictMaterial21 mat) hclear

/-- H1 for an arbitrary call record and store: every covered clear passing
issued record satisfies terminal cube validity at the W42 witness. -/
theorem valid_general (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : StdU16TrailingZerosAdopted16Nov)
    (cc : I1.Compilation) (bank : PaymentBank cc) {C D : Type} (s : CallInputs21 C D)
    (store : PVSim.Prelude.Store) :
    PTOP.ComposeFinalW.validCov PTOP.Satisfier.Native.pivot PTOP.Satisfier.base
      (PTOP.ConcreteSources.aSource PTOP.Satisfier.base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g
        PTOP.Satisfier.base (PTOP.TraceModelP.elig PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g)
        (PTOP.TraceModelP.depR PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g))
      PTOP.Satisfier.Payment.terminal
      (PTOP.ConcreteSources2Pivot.bTyped PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g
        PTOP.Satisfier.base (PTOP.TraceModelP.elig PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g)
        (PTOP.TraceModelP.depR PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g))
      (PTOP.ComposeInstance42P.issued42 PTOP.Satisfier.Native.g PTOP.Satisfier.Payment.rep
        PTOP.Satisfier.ext PTOP.Satisfier.Native.queryPoint PTOP.Satisfier.Native.foldPoint
        s
        store)
      (PTOP.ComposeStopV.CovPrefix37
        s
        store)
      (fun tc => ¬ PTOP.ComposeStop45P.poleTC45
        s
        store PTOP.Satisfier.Payment.rep PTOP.Satisfier.Payment.pre 0
        .privateTransfer tc)
      (PTOP.ComposeInstance42P.W42 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g
        PTOP.Satisfier.Payment.rep PTOP.Satisfier.ext PTOP.Satisfier.Payment.pre 0 .privateTransfer
        PTOP.Satisfier.Native.queryPoint PTOP.Satisfier.Native.foldPoint
        s
        store) := by
  intro tc _ hclear hp
  rw [issued_witness44]
  have hc := Classical.not_not.mp hclear
  have hpivot : PTOP.Satisfier.Native.pivot ∉ (PTOP.ComposeInstance42P.issued42 PTOP.Satisfier.Native.g
      PTOP.Satisfier.Payment.rep PTOP.Satisfier.ext PTOP.Satisfier.Native.queryPoint
      PTOP.Satisfier.Native.foldPoint
      s
      store tc).inactive := by
    rcases hp with ⟨_, _, _, hgeo, _⟩
    exact hgeo.1
  exact payment_boundary platform std trailing PTOP.Satisfier.Native.pivot _
    (issued_terminal_shape44 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g
      PTOP.Satisfier.Native.terminal_shape PTOP.Satisfier.Payment.rep PTOP.Satisfier.ext
      PTOP.Satisfier.Native.queryPoint PTOP.Satisfier.Native.foldPoint _ _ tc)
    hpivot native_shift_on10 cc bank hc

/-- H1 at the real payment, in the target's displayed form. -/
theorem valid_of_bank (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : StdU16TrailingZerosAdopted16Nov)
    (cc : I1.Compilation) (bank : PaymentBank cc) :
    ∀ pc : (↥(PTOP.AspisPrivacyCertificate57cP.AD57 PTOP.Satisfier.Payment.call
        PTOP.Satisfier.Payment.initialStore) → AspisV8R19.SourceDuplexStep.State) ×
        PTOP.AspisPrivacyCertificate50P.PC50,
    PTOP.ComposeFinalW.validCov PTOP.Satisfier.Native.pivot PTOP.Satisfier.base
      (PTOP.ConcreteSources.aSource PTOP.Satisfier.base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g
        PTOP.Satisfier.base (PTOP.TraceModelP.elig PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g)
        (PTOP.TraceModelP.depR PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g))
      PTOP.Satisfier.Payment.terminal
      (PTOP.ConcreteSources2Pivot.bTyped PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g
        PTOP.Satisfier.base (PTOP.TraceModelP.elig PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g)
        (PTOP.TraceModelP.depR PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g))
      (PTOP.ComposeInstance42P.issued42 PTOP.Satisfier.Native.g PTOP.Satisfier.Payment.rep
        PTOP.Satisfier.ext PTOP.Satisfier.Native.queryPoint PTOP.Satisfier.Native.foldPoint
        (PTOP.AspisPrivacyCertificate50P.withCoins50 PTOP.Satisfier.Payment.call pc.2)
        PTOP.Satisfier.Payment.initialStore)
      (PTOP.ComposeStopV.CovPrefix37
        (PTOP.AspisPrivacyCertificate50P.withCoins50 PTOP.Satisfier.Payment.call pc.2)
        PTOP.Satisfier.Payment.initialStore)
      (fun tc => ¬ PTOP.ComposeStop45P.poleTC45
        (PTOP.AspisPrivacyCertificate50P.withCoins50 PTOP.Satisfier.Payment.call pc.2)
        PTOP.Satisfier.Payment.initialStore PTOP.Satisfier.Payment.rep PTOP.Satisfier.Payment.pre 0
        .privateTransfer tc)
      (PTOP.ComposeInstance42P.W42 PTOP.Satisfier.Native.pivot PTOP.Satisfier.Native.g
        PTOP.Satisfier.Payment.rep PTOP.Satisfier.ext PTOP.Satisfier.Payment.pre 0 .privateTransfer
        PTOP.Satisfier.Native.queryPoint PTOP.Satisfier.Native.foldPoint
        (PTOP.AspisPrivacyCertificate50P.withCoins50 PTOP.Satisfier.Payment.call pc.2)
        PTOP.Satisfier.Payment.initialStore) := fun pc => valid_general platform std trailing cc bank
  (PTOP.AspisPrivacyCertificate50P.withCoins50 PTOP.Satisfier.Payment.call pc.2)
  PTOP.Satisfier.Payment.initialStore

#print axioms valid_general
#print axioms valid_of_bank
#print axioms withChallenge_shape
#print axioms material_cube_clear_of_bank
end PTOP.Satisfier.Close
end
