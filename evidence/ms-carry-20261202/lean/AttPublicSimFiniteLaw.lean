/- Attempt-count port of PublicSimFiniteLaw.lean at b9abdd62844.
Source SHA-256: 39138f9310e6e090739ea472122d45cc187f33500b52c4f5db086593a9ecae7f.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicSimFiniteLaw
import AttSimAdapter
import PublicSimAdapter
import PublicSeedFiniteLaw

noncomputable section
open Classical
namespace ManySpend.AttSampler
open ManySpend.PublicSampler hiding adapterLaw adapterLaw_mass adapterResult adapterResult_visible adapter_reply_patch_law callDraw_wire_observed expectation_publicSeedLaw observedWireReply publicSeedLaw publicTapeLaw simulateP wireReply
open ManySpend.AttSampler
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
local notation "Wire" => ManySpend.AttSampler.Wire
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] Finset.univ Fintype.card supportT publicJoint publicTCReader publicIssued

attribute [local irreducible] tapeExpect simLaw callDraw callStore adapterResult

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)



open HonestCall ManySpend.FiniteLaw

/-- Concrete finite probability law of one public attempt seed. Positivity and
normalization are fields of Law, supplied by the generic finite construction. -/
def publicSeedLaw : Law (AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) := by
  letI (t : ReplayTC → State) : Nonempty (FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t) :=
    (PTOP.ComposeSupportW.supportT_nonemptyW pivot base terminal
      (fun _ : Unit => publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint
        (publicTCReader t)) ()).to_subtype
  exact dependentLaw

theorem expectation_publicSeedLaw
    (test : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint → ℚ) :
    expectation (publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint) test =
      seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint test := by
  letI (t : ReplayTC → State) : Nonempty (FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t) :=
    (PTOP.ComposeSupportW.supportT_nonemptyW pivot base terminal
      (fun _ : Unit => publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint
        (publicTCReader t)) ()).to_subtype
  exact expectation_dependentLaw test

def publicTapeLaw : Law (Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :=
  tapeLaw (publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint) PTOP.CallLawPivot.K

/-- The full adapter distribution includes its retained store, although only
its joint reply/patch projection is identified with simLaw below. -/
def adapterLaw (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (dig : State) :=
  push (publicTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint)
    (fun tape => adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig)

/-- Interface mass, preserving every correlation between the wire reply and
its patches. The one-call coins are fixed; their wallet law is composed later. -/
theorem adapterLaw_mass (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (dig : State)
    (observe : Reply ManySpend.AttSampler.Wire × HonestCall.Rev2.Patch Bytes State → Prop) :
    (adapterLaw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc dig).mass (fun z => observe z.1) =
    simLaw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id
        (fun obs => observe (wireReply serialize x pc obs,PTOP.AspisPrivacyCertificate62.outputReads62 obs)) := by
  rw [adapterLaw,mass_expectation,expectation_push,publicTapeLaw,expectation_tapeLaw]
  have he : expectation (publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint) =
      seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint := by
    funext test
    exact expectation_publicSeedLaw pivot g base words layout tower ext terminal queryPoint foldPoint test
  rw [he]
  exact adapter_reply_patch_law pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant available serialize x st pc dig observe

end Simulator
end ManySpend.AttSampler
end
#print axioms ManySpend.AttSampler.expectation_publicSeedLaw
#print axioms ManySpend.AttSampler.adapterLaw_mass
