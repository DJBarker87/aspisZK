import AdaptiveFullPublication
import V1RenderMap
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

/-- Pure observation transport at the named call horizon, avoiding a literal
horizon match in the inherited observation_mapX statement. -/
theorem raw_model_map {Pi : Type} (publish : PVSim.Causal.Publication → Pi)
    (o : PTOP.CallLawPivot.Publication
      (Outcome31 (PVSim.Causal.Publication × List (Bytes × State))) PTOP.CallLawPivot.K) :
    modelOutput31 (mapCallX (fun z => (publish z.1,z.2)) o) =
      ManySpend.FullPublication.mapRaw publish (modelOutput31 o) := by
  cases o with
  | none => rfl
  | some z =>
    obtain ⟨i,out⟩ := z
    cases out with
    | inl tag => rfl
    | inr op => cases op <;> rfl

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




/-- Relabeling the full public publisher preserves every refusal and terminal. -/
theorem attemptDraw_map {Pi : Type} (publish : PVSim.Causal.Publication → Pi)
    (v : PublicView) (pc : PC50) (pv : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish k seed =
    mapOutcomeX (fun z => (publish z.1,z.2))
      (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc pv id k seed) := by
  unfold attemptDraw
  rw [render32_map]
  rfl

theorem callDraw_map {Pi : Type} (publish : PVSim.Causal.Publication → Pi)
    (v : PublicView) (pc : PC50) (pv : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish tape =
    ManySpend.FullPublication.mapRaw publish
      (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc pv id tape) := by
  unfold callDraw callOutcome runRetry
  have step : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish =
      fun k seed => mapOutcomeX (fun z => (publish z.1,z.2))
        (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc pv id k seed) := by
    funext k seed
    exact attemptDraw_map pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 publish v pc pv k seed
  rw [step,call_mapX,raw_model_map]

end Simulator
end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.attemptDraw_map
#print axioms ManySpend.PublicSampler.callDraw_map
