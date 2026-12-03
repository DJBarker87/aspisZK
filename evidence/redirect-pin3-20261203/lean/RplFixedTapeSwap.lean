import RplAttemptSwap
import RplTapeCoupling
import PublicSimFiniteLaw

noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeArithmetic27P
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Attempt
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier generatedAddressCarrier
attribute [local irreducible] publicTCReader supportT Finset.univ attemptAddressCarrier
variable (D : Finset Bytes) (blocked : Finset ↥D)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)

/-- Swap the chosen tree seed and oracle, retaining all other attempt records. -/
def fixedAttemptSwap (j : Fin PTOP.CallLawPivot.K) (H : ↥D → State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    (↥D → State) × Tape pivot g base words layout tower ext terminal queryPoint foldPoint :=
  ManySpend.RplTape.liftOne
    (fun z => attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover z.1 z.2)
    j (H,tape)

theorem fixedAttemptSwap_other (j k : Fin PTOP.CallLawPivot.K) (other : k ≠ j) (H : ↥D → State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover j H tape).2 k = tape k :=
  ManySpend.RplTape.liftOne_other _ j k other (H,tape)

/-- This is the full public-tape law, jointly with the finite oracle table. -/
theorem fixedAttemptSwap_mass (j : Fin PTOP.CallLawPivot.K)
    (test : ((↥D → State) × Tape pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ) :
    PTOP.PrivacyGame.average (fun H : ↥D → State =>
      tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint) PTOP.CallLawPivot.K
        (fun tape => test (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
          D blocked cover j H tape))) =
    PTOP.PrivacyGame.average (fun H : ↥D → State =>
      tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint) PTOP.CallLawPivot.K
        (fun tape => test (H,tape))) := by
  have seedE : ManySpend.FiniteLaw.expectation
      (publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint) =
      seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint := by
    funext probe
    exact expectation_publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint probe
  have localMass (probe : ((↥D → State) × AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ) :=
    attemptSwap_mass pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover probe
  have h := ManySpend.RplTape.liftOne_mass (ManySpend.FiniteLaw.uniformLaw (↥D → State))
    (publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint) PTOP.CallLawPivot.K j
    (fun z => attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover z.1 z.2)
    (fun probe => by simpa only [ManySpend.FiniteLaw.expectation_uniform, seedE] using localMass probe) test
  simpa only [ManySpend.FiniteLaw.expectation_uniform, expectation_tapeLaw, seedE, fixedAttemptSwap] using h

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.fixedAttemptSwap_other
#print axioms ManySpend.Rpl.fixedAttemptSwap_mass
