import RplTapeControl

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

/-- Select only a published attempt. Failure and exhaustion choose no tree map. -/
def publicationChoice {I P : Type} : Option (I × Outcome31 P) → Option I
  | some (i,.inr (some _)) => some i
  | _ => none

def selectedIndex (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) : Option (Fin PTOP.CallLawPivot.K) :=
  publicationChoice ((callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig id tape).map (fun z => (z.1,ManySpend.GuardIndep.tagOf z.2)))

def choiceTapeSwap (choice : Option (Fin PTOP.CallLawPivot.K))
    (z : (↥D → State) × Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :=
  choice.elim z (fun j => fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
    D blocked cover j z.1 z.2)

def selectedTapeSwap (v : PublicView) (pc : PC50) (anchor : (↥D → State) → State)
    (z : (↥D → State) × Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :=
  choiceTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover
    (selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc (anchor z.1) z.2) z

/-- A concrete joint law, with the exact public-attempt tape marginal. -/
def tableTapeLaw := ManySpend.FiniteLaw.bind (ManySpend.FiniteLaw.uniformLaw (↥D → State))
  (fun H => ManySpend.FiniteLaw.push (publicTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint)
    (fun tape => (H,tape)))

theorem tableTapeLaw_expectation
    (test : ((↥D → State) × Tape pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ) :
    ManySpend.FiniteLaw.expectation (tableTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint D) test =
      PTOP.PrivacyGame.average (fun H : ↥D → State =>
        tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint) PTOP.CallLawPivot.K
          (fun tape => test (H,tape))) := by
  have seedE : ManySpend.FiniteLaw.expectation
      (publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint) =
      seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint := by
    funext probe
    exact expectation_publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint probe
  simp only [tableTapeLaw, ManySpend.FiniteLaw.expectation_bind, ManySpend.FiniteLaw.expectation_push,
    ManySpend.FiniteLaw.expectation_uniform, publicTapeLaw, expectation_tapeLaw, seedE]

/-- The selector may read the oracle anchor: that coordinate must be retained
by each fixed-attempt map, rather than assumed independent of the choice. -/
theorem selectedTapeSwap_mass (v : PublicView) (pc : PC50) (anchor : (↥D → State) → State)
    (anchorKeep : ∀ j H tape, anchor
      (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover j H tape).1 = anchor H)
    (test : ((↥D → State) × Tape pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ) :
    PTOP.PrivacyGame.average (fun H : ↥D → State =>
      tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint) PTOP.CallLawPivot.K
        (fun tape => test (selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 D blocked cover v pc anchor (H,tape)))) =
    PTOP.PrivacyGame.average (fun H : ↥D → State =>
      tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint) PTOP.CallLawPivot.K
        (fun tape => test (H,tape))) := by
  have h := ManySpend.FiniteLaw.expectation_selected
    (tableTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint D)
    (fun z => selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc (anchor z.1) z.2)
    (choiceTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover)
    (by
      intro choice probe
      cases choice with
      | none => rfl
      | some j =>
        simpa only [tableTapeLaw_expectation, choiceTapeSwap, Option.elim_some] using
          fixedAttemptSwap_mass pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover j probe)
    (by
      intro choice z
      obtain ⟨H,tape⟩ := z
      cases choice with
      | none => rfl
      | some j =>
        simp only [choiceTapeSwap, Option.elim_some, anchorKeep j H tape]
        unfold selectedIndex
        exact congrArg publicationChoice
          (fixedAttemptSwap_shape pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 D blocked cover v pc (anchor H) id tape j H).symm)
    test
  simpa only [tableTapeLaw_expectation, selectedTapeSwap] using h

/-- Concrete anchor retention is discharged by blocking its coordinate. -/
theorem selectedTapeSwap_mass_at (v : PublicView) (pc : PC50) (q : ↥D) (hq : q ∈ blocked)
    (anchorValue : State → State)
    (test : ((↥D → State) × Tape pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ) :
    PTOP.PrivacyGame.average (fun H : ↥D → State =>
      tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint) PTOP.CallLawPivot.K
        (fun tape => test (selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 D blocked cover v pc (fun H => anchorValue (H q)) (H,tape)))) =
    PTOP.PrivacyGame.average (fun H : ↥D → State =>
      tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint) PTOP.CallLawPivot.K
        (fun tape => test (H,tape))) :=
  selectedTapeSwap_mass pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D blocked cover v pc _
    (fun j H tape => congrArg anchorValue
      (fixedAttemptSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
        D blocked cover j H tape q hq)) test

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.tableTapeLaw_expectation
#print axioms ManySpend.Rpl.selectedTapeSwap_mass
#print axioms ManySpend.Rpl.selectedTapeSwap_mass_at
