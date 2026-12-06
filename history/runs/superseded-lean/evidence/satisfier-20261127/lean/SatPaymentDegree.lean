import SatNativeDegree
import SatCall

noncomputable section
namespace PTOP.Satisfier.Payment
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeInstance42P PTOP.SpecAttemptPivot
open PVSim.Causal
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local instance] m31PrimeFact cm31Rootless qm31Rootless
attribute [local irreducible] arithmeticColumns23 pre call

theorem terminal_degree (pub : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (hw : I3.PublicWeightsOnPoints42 pub.w) (hs : I3.PublicShiftCoordinates42 pub.shift) :
    terminalDegree terminal pub :=
  degree_platform_free base semanticPublic pub hw hs

/-- Every issued challenge retains exactly the native weight and shift functions. -/
theorem issued_degree {C D : Type} (s : CallInputs21 C D) (store : PVSim.Prelude.Store)
    (tc : TCs42 s store) :
    terminalDegree terminal (issued42 Native.g rep ext Native.queryPoint Native.foldPoint s store tc) :=
  terminal_degree (issued42 Native.g rep ext Native.queryPoint Native.foldPoint s store tc)
    Native.weights_record Native.shift_coordinates

/-- The target's all-coin, all-issued-challenge degree premise. No pass or
coverage condition is needed for this algebraic statement. -/
theorem degree : ∀ pc : (↥(PTOP.AspisPrivacyCertificate57cP.AD57 call initialStore) →
      AspisV8R19.SourceDuplexStep.State) × PTOP.AspisPrivacyCertificate50P.PC50, ∀ c,
    PTOP.TypedSpecPivot.specPassT Native.pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g))
      (issued42 Native.g rep ext Native.queryPoint Native.foldPoint
        (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2) initialStore c)
      (PTOP.ConcreteSources2Pivot.bTyped Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g)) →
    terminalDegree terminal (issued42 Native.g rep ext Native.queryPoint Native.foldPoint
      (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2) initialStore c) := by
  intro pc c _
  exact issued_degree _ _ c

/-- Only received semantic operands and the round prefix are replaced. -/
def materialPublic (z : ArithmeticColumns23 F) (alpha : Fin 10 → F) :
    PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22 :=
  { Native.g with
    alpha := alpha
    challenge := semanticChallenges22 rep z.2
    eta := rep (z.2.later.getD 12 PVSim.Semantic.zero) }

/-- Isolate projection identities before inserting concrete material columns. -/
theorem arithmetic_degree (z : ArithmeticColumns23 F) (alpha : Fin 10 → F) :
    Degree27 10 alpha (oracle23 Native.g rep terminal z) :=
  (terminal_degree (materialPublic z alpha) Native.weights_record Native.shift_coordinates) z.1

/-- Exact all-material degree, including malformed parse defaults. -/
theorem material_degree : ∀ (mat : Material4) (alpha : Fin 10 → F),
    Degree27 10 alpha (oracle23 Native.g rep terminal
      (arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep
        pre 0 .privateTransfer (restrictMaterial21 mat))) := by
  intro mat alpha
  exact arithmetic_degree
    (arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep
      pre 0 .privateTransfer (restrictMaterial21 mat)) alpha

#print axioms issued_degree
#print axioms degree
#print axioms material_degree
end PTOP.Satisfier.Payment
end
