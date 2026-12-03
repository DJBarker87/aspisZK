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

attribute [local irreducible] attemptSample publicPublication publicTCReader

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




/-- Successful public attempt output is exactly one public publisher result. -/
theorem attemptDraw_published (v : PublicView) (pc : PC50) (pv : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (p : PVSim.Causal.Publication × List (Bytes × State))
    (h : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv id k seed = .inr (some p)) :
    ∃ fields, publicPublication g (canonicalRep22 base words tower) ext v id pv
      (publicCoins pc k).1 (publicTCReader seed.tc) fields seed.tr = p := by
  unfold attemptDraw at h
  exact render_published (publicEnvironment v pc pv k)
    (gatesAt (publicChallengeGates earlyGuard traceGuard guard4) (publicTCReader seed.tc))
    (fun fields (_ : Unit) => publicPublication g (canonicalRep22 base words tower) ext v id pv
      (publicCoins pc k).1 (publicTCReader seed.tc) fields seed.tr)
    () () () (attemptSample pivot g base words layout tower ext terminal queryPoint foldPoint seed) p h

end Simulator
end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.attemptDraw_published
