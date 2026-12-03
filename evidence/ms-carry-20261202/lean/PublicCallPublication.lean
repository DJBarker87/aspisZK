import PublicAttemptPublication
import PublicCallSampler
import PublicRetryReturned
import PublicRenderPublished
import PublicReplayNonce
import PublicPublicationAlignment
import PublicSimAdapter

noncomputable section
open Classical
namespace ManySpend.PublicSampler
open V1Close PTOP.AspisPrivacyCertificate62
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

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




/-- The nonce supplied to the wire serializer can be recovered from the raw
observation of every successful public call. -/
theorem callDraw_nonce (v : PublicView) (pc : PC50) (pv : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (i : Fin PTOP.CallLawPivot.K) (p : PVSim.Causal.Publication × List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv id tape = .inr (some (i,p))) :
    replayNonce p.2 = (publicCoins pc i.val).1 := by
  obtain ⟨seed,hs⟩ := runRetry_observed_published _ tape i p h
  obtain ⟨fields,hp⟩ := attemptDraw_published pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc pv i.val seed p hs
  rw [← hp]
  exact replayNonce_replayLogX _ _ _ _ _ _ _

/-- Public-call wire projection is a function of the statement and full raw
observation. Its implementation's PC50 argument is not exposed to observers. -/
theorem callDraw_wire_observed (v : PublicView) (pc : PC50) (pv : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (serialize : PVSim.Causal.Serializer8) :
    let obs := callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv id tape
    wireReply serialize v.publicInput pc obs = observedWireReply serialize v.publicInput obs := by
  dsimp only
  cases ho : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc pv id tape with
  | inl tag => rfl
  | inr op =>
    cases op with
    | none => rfl
    | some z =>
      obtain ⟨i,p⟩ := z
      simp only [wireReply,observedWireReply,callDraw_nonce pivot g base words layout tower ext terminal
        queryPoint foldPoint earlyGuard traceGuard guard4 v pc pv tape i p ho]

/-- Every programmed public-call output avoids the public-anchor grammar,
including failure and retry exhaustion (whose patch lists are empty). -/
theorem callDraw_no_public (v : PublicView) (pc : PC50) (pv : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (guard : sourcePublicCheck v.publicInput = true) :
    ∀ e ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv id tape),
      ¬ ManySpend2.AspisPublication.PublicShape e.1 := by
  intro e he
  cases ho : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc pv id tape with
  | inl tag => simp [ho,outputReads62] at he
  | inr op =>
    cases op with
    | none => simp [ho,outputReads62] at he
    | some z =>
      obtain ⟨i,p⟩ := z
      have hem : e ∈ p.2 := by simpa only [ho,outputReads62] using he
      obtain ⟨seed,hs⟩ := runRetry_observed_published _ tape i p ho
      obtain ⟨fields,hp⟩ := attemptDraw_published pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc pv i.val seed p hs
      rw [← hp] at hem
      exact publicPublication_no_public g (canonicalRep22 base words tower) ext v id pv
        (publicCoins pc i.val).1 (publicTCReader seed.tc) fields seed.tr guard e hem

end Simulator
end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.attemptDraw_published
#print axioms ManySpend.PublicSampler.callDraw_nonce
#print axioms ManySpend.PublicSampler.callDraw_wire_observed
#print axioms ManySpend.PublicSampler.callDraw_no_public
