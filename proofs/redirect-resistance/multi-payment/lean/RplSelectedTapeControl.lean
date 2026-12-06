import RplSelectedTapeSwap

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

attribute [local irreducible] attemptDraw callStore

theorem choiceTapeSwap_preserves_reads (choice : Option (Fin PTOP.CallLawPivot.K))
    (z : (↥D → State) × Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (q : ↥D) (hq : q ∈ blocked) :
    (choiceTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover choice z).1 q = z.1 q := by
  obtain ⟨H,tape⟩ := z
  cases choice with
  | none => rfl
  | some j =>
    exact fixedAttemptSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
      D blocked cover j H tape q hq

theorem selectedTapeSwap_preserves_reads (v : PublicView) (pc : PC50) (anchor : (↥D → State) → State)
    (z : (↥D → State) × Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (q : ↥D) (hq : q ∈ blocked) :
    (selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v pc anchor z).1 q = z.1 q := by
  unfold selectedTapeSwap
  exact choiceTapeSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
    D blocked cover _ z q hq

/-- Choice of one map retains nonce reservations at the unchanged anchor. -/
theorem choiceTapeSwap_store {Pi : Type} (v : PublicView) (pc : PC50) (dig : State)
    (publish0 : PVSim.Causal.Publication → Pi) (choice : Option (Fin PTOP.CallLawPivot.K))
    (H : ↥D → State) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    callStore pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig publish0 tape =
    callStore pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig publish0
      (choiceTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover choice (H,tape)).2 := by
  cases choice with
  | none => rfl
  | some j =>
    exact fixedAttemptSwap_store pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v pc dig publish0 tape j H

theorem selectedTapeSwap_store {Pi : Type} (v : PublicView) (pc : PC50) (anchor : (↥D → State) → State)
    (publish0 : PVSim.Causal.Publication → Pi)
    (H : ↥D → State) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    callStore pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc (anchor H) publish0 tape =
    callStore pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc (anchor H) publish0
      (selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 D blocked cover v pc anchor (H,tape)).2 := by
  unfold selectedTapeSwap
  exact choiceTapeSwap_store pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D blocked cover v pc (anchor H) publish0 _ H tape

/-- Every attempt not selected for publication is unchanged as a whole record. -/
theorem selectedTapeSwap_other (v : PublicView) (pc : PC50) (anchor : (↥D → State) → State)
    (H : ↥D → State) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (k : Fin PTOP.CallLawPivot.K)
    (other : selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc (anchor H) tape ≠ some k) :
    (selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v pc anchor (H,tape)).2 k = tape k := by
  unfold selectedTapeSwap choiceTapeSwap
  cases hc : selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc (anchor H) tape with
  | none => rfl
  | some j =>
    apply fixedAttemptSwap_other pivot g base words layout tower ext terminal queryPoint foldPoint
      D blocked cover j k _ H tape
    intro h
    subst k
    exact other hc

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.selectedTapeSwap_preserves_reads
#print axioms ManySpend.Rpl.selectedTapeSwap_store
#print axioms ManySpend.Rpl.selectedTapeSwap_other
