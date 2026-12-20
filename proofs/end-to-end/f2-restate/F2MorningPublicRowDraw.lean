import F2MorningFiniteRowDraw
import F2MorningPublicSimulatorCode

/-! The existing public simulator seed uses four dependent uniform draws
per attempt and eight independent attempts per row tape. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP PTOP.ComposeArithmetic22P PTOP.ComposeChallenge40P
open AspisV8R19.SourceDuplexStep (State)
open V1Close (PublicProtocol protocolLayout ReplayTC publicIssued publicTCReader)

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.univ Fintype.card
attribute [local irreducible] publicTCReader publicIssued

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
variable {pivot : Fin 10 → Bool} (P : PublicProtocol pivot K E)

abbrev RowAttempt :=
  AttemptSeed pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
    P.terminal P.queryPoint P.foldPoint

def rowAttemptDraw : FiniteDraw (RowAttempt P) 4 := by
  letI (t : ReplayTC → State) : Nonempty
      (FieldSeed pivot P.g P.base P.words P.tower P.ext P.terminal P.queryPoint P.foldPoint t) :=
    (PTOP.ComposeSupportW.supportT_nonemptyW pivot P.base P.terminal
      (fun _ : Unit => publicIssued P.g (canonicalRep22 P.base P.words P.tower) P.ext
        P.queryPoint P.foldPoint (publicTCReader t)) ()).to_subtype
  exact FiniteDraw.dependent

theorem rowAttemptDraw_expectation (test : RowAttempt P → ℚ) :
    expectation (FiniteDraw.eval (rowAttemptDraw P)) test =
      expectation (publicSeedLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint) test := by
  simp only [rowAttemptDraw, FiniteDraw.dependent, FiniteDraw.eval, publicSeedLaw, dependentLaw,
    expectation_bind, expectation_point, expectation_push]

def rowDraw : FiniteDraw (SimulatorTape P) (4 * PTOP.CallLawPivot.K) :=
  FiniteDraw.attempts (rowAttemptDraw P) PTOP.CallLawPivot.K

theorem rowDraw_count : 4 * PTOP.CallLawPivot.K = 32 := rfl

theorem rowDraw_expectation {m : Nat} (rows : Fin m → PublicProtocol pivot K E) (j : Fin m)
    (test : SimulatorTape (rows j) → ℚ) :
    expectation (FiniteDraw.eval (rowDraw (rows j))) test = expectation (Multi.rowTapeLaw rows j) test := by
  unfold rowDraw Multi.rowTapeLaw publicTapeLaw
  rw [FiniteDraw.expectation_attempts, expectation_tapeLaw, expectation_tapeLaw]
  have he := funext (rowAttemptDraw_expectation (rows j))
  rw [he]

#print axioms rowDraw_expectation
end AspisE2E.F2Morning.Probe
