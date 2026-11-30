import V1PublicPublicationLaw
import V1AttemptKernel
import V1PublicJoint
import V1CallExpectation
import V1InstalledCarriers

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

/-- Public-only candidate attempt expectation. The original source role cover
and selected pre columns do not occur in its type or body. Its equality with
baselineInput62 is NOT asserted by this definition. -/
def simAttemptExpect {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi) (k : Nat) (test : Outcome31 (Pi × List (Bytes × State)) → ℚ) : ℚ :=
  average (fun t : ReplayTC → State =>
    let tc := publicTCReader t
    average (fun tr : PublicTR (decodePublic40 tc).queries → State =>
      let emit := fun fields (_ : Unit) => publicPublication g (canonicalRep22 base words tower) ext
        v publish0 pv (publicCoins pc k).1 tc fields tr
      let e := publicEnvironment v pc pv k
      let gates := gatesAt (publicChallengeGates earlyGuard traceGuard guard4) tc
      let fail := push uniform (publicJoint pivot g base words layout tower) none
      fail * test (render32 e gates emit () () () none) +
        (1-fail) * publicFieldExpect pivot base (ConcreteSources.aSource base 10)
          (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          terminal (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          (publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint tc)
          (fun y => test (render32 e gates emit () () () (some y)))))

/-- Event form of the candidate simulator, preserving all eight attempts,
terminal tags, successful attempt indices, full publication and replay.
The public digest pv is supplied by the common oracle wrapper below.
Baseline factorization and the headline distance remain separate obligations. -/
def simLaw {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi) (observe : Observation31 (Pi × List (Bytes × State)) → Prop) : ℚ :=
  callExpectation (simAttemptExpect pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc pv publish0) retry31 8 0
    (fun z => indicator (observe (modelOutput31 z)))

variable (index : Nat) (variant : R0P.Variant) (domain : Nat → F × F)
set_option hygiene false in
local notation "Build" => publicI52 pivot g base layout words tower ext index variant terminal
  domain queryPoint foldPoint earlyGuard traceGuard guard4

/-- The zero array is used only to witness membership of the public anchor.
The resulting byte address is v.publicInput.pubBytes. -/
def publicAnchor (v : PublicView) : PublicAddress Build v :=
  addressIn Build v 0 (anchor57 (Build v 0) v.walletLocal.store)

theorem publicAnchor_value (v : PublicView) :
    (publicAnchor pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      index variant domain v).val = v.publicInput.pubBytes := by
  unfold publicAnchor
  rw [addressIn_value]
  rfl

/-- Common-oracle version, with no selected witness parameter. The event may
be instantiated with a two-phase observer after observation-carrier transport. -/
def simLawOnPublicOracle {Pi : Type} (v : PublicView)
    (H : PublicAddress Build v → State) (pc : PC50) (publish0 : Publication → Pi)
    (observe : (PublicAddress Build v → State) → Observation31 (Pi × List (Bytes × State)) → Prop) : ℚ :=
  simLaw pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
    v pc (H (publicAnchor pivot g base words layout tower ext terminal queryPoint foldPoint earlyGuard
      traceGuard guard4 index variant domain v)) publish0 (observe H)

end Simulator
#print axioms simAttemptExpect
#print axioms simLaw
#print axioms publicAnchor_value
#print axioms simLawOnPublicOracle
end V1Close
