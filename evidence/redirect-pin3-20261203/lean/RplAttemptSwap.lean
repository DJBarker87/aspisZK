import RplAttemptCarrier
import RplDependentSeedSwap
import RplFintypeCore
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
attribute [local irreducible] publicTCReader supportT Finset.univ attemptAddressCarrier
variable (D : Finset Bytes) (blocked : Finset ↥D)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)

/-- All finite-table arithmetic stays in this parameter of the generic seed map. -/
def attemptTableMove (tc : ReplayTC → State) (_ : JointSeed pivot g base words layout tower)
    (f : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint tc) :
    FiniteTable D (publicTRPositions (decodePublic40 (publicTCReader tc)).queries) →
      FiniteTable D (publicTRPositions (decodePublic40 (publicTCReader tc)).queries) :=
  adaptiveGeneratedSwap g base words tower ext (decodePublic40 (publicTCReader tc)).queries
    (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint tc f)
    D blocked ((attemptAddressCarrier_cover pivot g base words tower ext terminal queryPoint foldPoint tc f).trans cover)

/-- Retain transcript, joint and fields; return the changed oracle and tree together. -/
def attemptSwap (H : ↥D → State)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    (↥D → State) × AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint :=
  ManySpend.RplDependent.swapSeed
    (attemptTableMove pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover) H seed

theorem attemptSwap_tc (H : ↥D → State)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    (attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover H seed).2.tc = seed.tc :=
  ManySpend.RplDependent.swapSeed_tc _ H seed

theorem attemptSwap_joint (H : ↥D → State)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    (attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover H seed).2.joint = seed.joint :=
  ManySpend.RplDependent.swapSeed_joint _ H seed

theorem attemptSwap_fields (H : ↥D → State)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    HEq (attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover H seed).2.fields seed.fields :=
  ManySpend.RplDependent.swapSeed_fields_heq _ H seed

/-- One full public-attempt law jointly with its finite oracle table. No
success, guard, rank or payment hypothesis is used. -/
theorem attemptSwap_mass
    (test : ((↥D → State) × AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ) :
    PTOP.PrivacyGame.average (fun H : ↥D → State =>
      seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint
        (fun seed => test (attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
          D blocked cover H seed))) =
    PTOP.PrivacyGame.average (fun H : ↥D → State =>
      seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint
        (fun seed => test (H,seed))) := by
  unfold seedExpect attemptSwap
  apply ManySpend.RplDependent.swapSeed_mass
  intro tc j f probe
  have h := adaptiveGeneratedSwap_mass g base words tower ext (decodePublic40 (publicTCReader tc)).queries
      (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint tc f) D blocked
      ((attemptAddressCarrier_cover pivot g base words tower ext terminal queryPoint foldPoint tc f).trans cover)
      (fun i => decoded_query_bounds (publicTCReader tc) i.val) probe
  exact ManySpend.RplFiniteInstance.transport _ _
    (fun inst : Fintype (FiniteTable D (publicTRPositions (decodePublic40 (publicTCReader tc)).queries)) =>
      @ManySpend.RplTable.mean _ inst
        (fun t => probe (attemptTableMove pivot g base words layout tower ext terminal queryPoint foldPoint
          D blocked cover tc j f t)) = @ManySpend.RplTable.mean _ inst probe) h

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.attemptSwap_tc
#print axioms ManySpend.Rpl.attemptSwap_joint
#print axioms ManySpend.Rpl.attemptSwap_fields
#print axioms ManySpend.Rpl.attemptSwap_mass
