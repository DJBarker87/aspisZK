import RplFixedTapeSwap
import RplAttemptControl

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

/-- Every finite blocked oracle coordinate is retained by a fixed-attempt map. -/
theorem fixedAttemptSwap_preserves_reads (j : Fin PTOP.CallLawPivot.K) (H : ↥D → State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (q : ↥D) (hq : q ∈ blocked) :
    (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover j H tape).1 q = H q :=
  attemptSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
    D blocked cover H (tape j) q hq

/-- A fixed-attempt map leaves the original complete stopping shape intact. -/
theorem fixedAttemptSwap_shape {Pi : Type} (v : PublicView) (pc : PC50) (dig : State)
    (publish0 : PVSim.Causal.Publication → Pi)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (H : ↥D → State) :
    (callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig publish0 tape).map (fun z => (z.1,ManySpend.GuardIndep.tagOf z.2)) =
    (callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig publish0
      (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        D blocked cover j H tape).2).map (fun z => (z.1,ManySpend.GuardIndep.tagOf z.2)) := by
  unfold callOutcome
  apply ManySpend.GuardIndep.call_tag
  intro k
  by_cases h : k = j
  · subst k
    simp only [fixedAttemptSwap, ManySpend.RplTape.liftOne, replaceSeed_at]
    exact attemptSwap_tag pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v pc dig publish0 _ H (tape j)
  · rw [fixedAttemptSwap_other pivot g base words layout tower ext terminal queryPoint foldPoint
      D blocked cover j k h H tape]

/-- Retained nonce reservations are unchanged, including aborting calls. -/
theorem fixedAttemptSwap_store {Pi : Type} (v : PublicView) (pc : PC50) (dig : State)
    (publish0 : PVSim.Causal.Publication → Pi)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (H : ↥D → State) :
    callStore pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig publish0 tape =
    callStore pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig publish0
      (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover j H tape).2 := by
  have h := congrArg (fun z : Option (Fin PTOP.CallLawPivot.K × Outcome31 Unit) =>
    z.elim PTOP.CallLawPivot.K (fun p => p.1.val+1))
    (fixedAttemptSwap_shape pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v pc dig publish0 tape j H)
  simp only [Option.elim_map, Function.comp_def] at h
  unfold callStore
  dsimp only
  exact congrArg (publicStoreAt v pc dig) h

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.fixedAttemptSwap_preserves_reads
#print axioms ManySpend.Rpl.fixedAttemptSwap_shape
#print axioms ManySpend.Rpl.fixedAttemptSwap_store
