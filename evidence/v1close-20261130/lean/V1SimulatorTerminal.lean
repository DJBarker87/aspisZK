import V1SimulatorBranches
import V1TerminalBaseline

noncomputable section
open Classical
namespace V1Close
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

/-- The public simulator and the already proved initial-terminal baseline
have exactly the same observation, without evaluating any later attempt. -/
theorem simLaw_terminal {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi) (observe : Observation31 (Pi × List (Bytes × State)) → Prop)
    (failure : ¬ publicEntry v pc) :
    simLaw pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      v pc pv publish0 observe = terminalSimLaw v pc observe := by
  cases he : environment31 (publicCoins pc 0) (v.walletLocal.available 0) v.walletLocal.store with
  | none => exact False.elim (failure he)
  | some tag =>
    have ht : (publicEnvironment v pc pv 0).prelude () = some tag := he
    unfold simLaw
    rw [callExpectation]
    rw [simAttemptExpect_terminal pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 0 _ tag ht]
    simp only [retry31,modelOutput31,terminalSimLaw,he]
    exact if_neg (by trivial)
end Simulator
#print axioms simLaw_terminal
end V1Close
