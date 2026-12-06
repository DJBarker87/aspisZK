import RplAdaptiveGeneratedSwap
import RplSelectedCoherence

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
attribute [local irreducible] publicTCReader supportT Finset.univ

/-- The complete field record actually passed to pubOf50 on a sampled success. -/
def seedFieldsFull (tc : ReplayTC → State)
    (f : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint tc) : Full F E 10 64 22 :=
  injectU f.val.1.val + f.val.2.2

/-- One fixed finite carrier for every transcript, support field and tree table.
The union is symbolic and is never enumerated by kernel reduction. -/
def attemptAddressCarrier : Finset Bytes :=
  Finset.univ.biUnion (fun tc : ReplayTC → State =>
    Finset.univ.biUnion (fun f : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint tc =>
      generatedAddressCarrier g (canonicalRep22 base words tower) ext
        (decodePublic40 (publicTCReader tc)).queries
        (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint tc f)))

theorem attemptAddressCarrier_cover (tc : ReplayTC → State)
    (f : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint tc) :
    generatedAddressCarrier g (canonicalRep22 base words tower) ext
      (decodePublic40 (publicTCReader tc)).queries
      (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint tc f) ⊆
        attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint := by
  intro q hq
  unfold attemptAddressCarrier
  exact Finset.mem_biUnion.mpr ⟨tc, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, hq⟩⟩

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.attemptAddressCarrier_cover
