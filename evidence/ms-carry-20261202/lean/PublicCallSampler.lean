import PublicAttemptSampler
import PublicRetrySampler

noncomputable section
open Classical
namespace ManySpend.PublicSampler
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

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)



/-- Complete public-only draw, retaining indexed internal terminals until
modelOutput31 applies the selected observation map. -/
def callOutcome {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :=
  runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc pv publish0) retry31 PTOP.CallLawPivot.K 0 tape

def callDraw {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :=
  modelOutput31 (callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc pv publish0 tape)

/-- Exact law of the whole deterministic public draw, including all retries,
terminal tags, the full publication and its replay. -/
theorem callDraw_law {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi)
    (observe : Observation31 (Pi × List (Bytes × State)) → Prop) :
    tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint)
      PTOP.CallLawPivot.K (fun tape => indicator
        (observe (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc pv publish0 tape))) =
    simLaw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 observe := by
  unfold callDraw callOutcome
  rw [runRetry_law _ (seedExpect_const pivot g base words layout tower ext terminal queryPoint foldPoint)
    (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0) retry31 PTOP.CallLawPivot.K 0
    (fun z => indicator (observe (modelOutput31 z)))]
  have kernels : (fun k test => seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint
      (fun seed => test (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc pv publish0 k seed))) =
      simAttemptExpect pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc pv publish0 := by
    funext k test
    exact attemptDraw_law pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 k test
  rw [kernels]
  rfl

/-- Retained reservations are computed from the ACTUAL internal stopping index.
Observable terminal tags alone erase that index, so their marginal equality
cannot be used to assert a joint law of these stores. -/
def callStore {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) : Store :=
  let z := callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc pv publish0 tape
  let used := z.elim PTOP.CallLawPivot.K (fun p => p.1.val+1)
  publicStoreAt v pc pv used

end Simulator
end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.callDraw_law
