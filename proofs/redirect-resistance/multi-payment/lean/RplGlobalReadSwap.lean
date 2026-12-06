import RplGlobalCallSwap
import RplSelectedTapeControl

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
open ManySpend.PublicSampler ManySpend.FiniteTree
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

set_option hygiene false in
local notation "Seed" => ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint

/-- State the oracle equality as a function before taking its coordinate. -/
theorem campaignSeedSwap_oracle (v : PublicView) (anchor : (↥D → State) → State)
    (z : (↥D → State) × Seed) :
    (campaignSeedSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v anchor z).1 =
    (selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v z.2.simCoins anchor (z.1,z.2.publicTape)).1 := rfl

theorem campaignSeedSwap_preserves_reads (v : PublicView) (anchor : (↥D → State) → State)
    (z : (↥D → State) × Seed) (q : ↥D) (hq : q ∈ blocked) :
    (campaignSeedSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v anchor z).1 q = z.1 q := by
  rw [campaignSeedSwap_oracle]
  exact selectedTapeSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D blocked cover v z.2.simCoins anchor (z.1,z.2.publicTape) q hq

theorem globalCallSwap_oracle (v : PublicView) (anchor : (↥D → State) → State)
    (u : AspisRR.RealSwap.CallDraw Bytes State Seed) :
    (globalCallSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v anchor u).1 =
    extendTable D u.1 (campaignSeedSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v anchor ((fun q : ↥D => u.1 q.val),u.2.1)).1 := rfl

/-- Exact first conjunct required of phi by SimSwapCloseBelow. Reads outside D
are retained automatically; only their intersection with D must be blocked. -/
theorem globalCallSwap_preserves_reads (v : PublicView) (anchor : (↥D → State) → State)
    (s : HonestCall.Rev2.OracleState Bytes State)
    (readCover : ∀ q : ↥D, ∀ o, (q.val,o) ∈ s.reads → q ∈ blocked)
    (u : AspisRR.RealSwap.CallDraw Bytes State Seed) (q : Bytes) (o : HonestCall.Origin)
    (hread : (q,o) ∈ s.reads) :
    (globalCallSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v anchor u).1 q = u.1 q := by
  rw [globalCallSwap_oracle]
  by_cases hq : q ∈ D
  · simp only [extendTable, dif_pos hq]
    exact campaignSeedSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v anchor ((fun p : ↥D => u.1 p.val),u.2.1)
      ⟨q,hq⟩ (readCover ⟨q,hq⟩ o hread)
  · simp only [extendTable, dif_neg hq]

/-- All permitted conditioning events are retained by the total global map. -/
theorem globalCallSwap_readDetermined (v : PublicView) (anchor : (↥D → State) → State)
    (s : HonestCall.Rev2.OracleState Bytes State)
    (readCover : ∀ q : ↥D, ∀ o, (q.val,o) ∈ s.reads → q ∈ blocked)
    (G : AspisRR.RealSwap.CallDraw Bytes State Seed → Prop)
    (hG : AspisRR.RealSwap.ReadDetermined s G) (u : AspisRR.RealSwap.CallDraw Bytes State Seed) :
    G (globalCallSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D blocked cover v anchor u) ↔ G u := by
  apply (hG u _ _).symm
  intro q o ho
  exact (globalCallSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D blocked cover v anchor s readCover u q o ho).symm

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.campaignSeedSwap_preserves_reads
#print axioms ManySpend.Rpl.globalCallSwap_preserves_reads
#print axioms ManySpend.Rpl.globalCallSwap_readDetermined
