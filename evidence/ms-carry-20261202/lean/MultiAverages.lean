import MultiSeed
import AbstractCutBound

noncomputable section
open Classical
namespace ManySpend.Multi
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)
open HonestCall ManySpend.FiniteLaw ManySpend.PublicProvider

/-- One fixed law on ALL dependent public tapes, common to every table h.
A selected public statement reads just one of its coordinates. -/
def tableTapeLaw : Law (∀ i, TapeFor P i) :=
  piLaw m (TapeFor P) (rowTapeLaw P)

/-- Even when the chosen row depends on a fixed adaptive prefix/table, its
coordinate has exactly that row's scalar public-tape law. -/
theorem tableTapeLaw_coordinate (i : Fin m) (test : TapeFor P i → ℚ) :
    expectation (tableTapeLaw P) (fun tapes => test (tapes i)) =
      expectation (rowTapeLaw P i) test :=
  piLaw_coordinate m (TapeFor P) (rowTapeLaw P) i test

/-- The existing abstract_cut theorem already accepts arbitrary tape types.
Use the whole dependent product as its tape variable, with no change to the
probability argument or its real-plus-twice-simulated exception coefficients. -/
theorem tableSeedLaw_E3 (wallet : Law PC50) (f : TableSeed P → ℚ) :
    expectation (tableSeedLaw P wallet) f =
      E3 wallet (tableTapeLaw P) (fun r σ t => f ⟨r,σ,t⟩) := by
  unfold tableSeedLaw tableTapeLaw E3
  simp only [expectation_bind,expectation_push]

end ManySpend.Multi
end
#print axioms ManySpend.Multi.tableTapeLaw_coordinate
#print axioms ManySpend.Multi.tableSeedLaw_E3
