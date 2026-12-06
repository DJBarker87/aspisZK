import AttPublicSimFiniteLaw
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

/-- The enriched adapter uses exactly the original public tape distribution. -/
theorem publicTapeLaw_eq :
    publicTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint =
      ManySpend.PublicSampler.publicTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint := rfl
end Simulator
end ManySpend.AttSampler
end
#print axioms ManySpend.AttSampler.publicTapeLaw_eq
