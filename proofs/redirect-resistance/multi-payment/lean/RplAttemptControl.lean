import RplAttemptReadInvariant
import RplSeedOracle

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

/-- The blocked finite oracle coordinates are unchanged by the full seed map. -/
theorem attemptSwap_preserves_reads (H : ↥D → State)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (q : ↥D) (hq : q ∈ blocked) :
    (attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover H seed).1 q = H q := by
  apply ManySpend.RplDependent.swapSeed_oracle_of
  exact attemptTableMove_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
    D blocked cover seed.tc seed.joint seed.fields (Sum.elim H seed.tr) q hq

/-- The selected seed's outcome shape is unaffected, for every supplied anchor. -/
theorem attemptSwap_tag {Pi : Type} (v : PublicView) (pc : PC50) (dig : State)
    (publish0 : PVSim.Causal.Publication → Pi) (k : Nat) (H : ↥D → State)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    ManySpend.GuardIndep.tagOf (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig publish0 k seed) =
    ManySpend.GuardIndep.tagOf (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig publish0 k
      (attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover H seed).2) := by
  exact ManySpend.GuardIndep.guard_indep_tree pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig publish0 k seed
    (fun c => attemptTableMove pivot g base words layout tower ext terminal queryPoint foldPoint
      D blocked cover seed.tc seed.joint seed.fields (Sum.elim H seed.tr) (Sum.inr c))

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.attemptSwap_preserves_reads
#print axioms ManySpend.Rpl.attemptSwap_tag
