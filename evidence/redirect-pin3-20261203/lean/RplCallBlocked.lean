import RplGlobalReadSwap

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

/-- Protect the old read history, installed patches, and the initial anchor.
Only their intersection with the finite oracle carrier is needed. -/
def callBlocked (D : Finset Bytes) (s : HonestCall.Rev2.OracleState Bytes State)
    (q0 : Bytes) : Finset ↥D :=
  Finset.univ.filter (fun q => (∃ o, (q.val,o) ∈ s.reads) ∨
    (∃ a owner, (q.val,a,owner) ∈ s.patches) ∨ q.val = q0)

theorem callBlocked_read (D : Finset Bytes) (s : HonestCall.Rev2.OracleState Bytes State)
    (q0 : Bytes) (q : ↥D) (o : HonestCall.Origin) (h : (q.val,o) ∈ s.reads) :
    q ∈ callBlocked D s q0 := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨o,h⟩⟩

theorem callBlocked_patch (D : Finset Bytes) (s : HonestCall.Rev2.OracleState Bytes State)
    (q0 : Bytes) (q : ↥D) (a : State) (owner : Nat) (h : (q.val,a,owner) ∈ s.patches) :
    q ∈ callBlocked D s q0 := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨a,owner,h⟩)⟩

theorem callBlocked_anchor (D : Finset Bytes) (s : HonestCall.Rev2.OracleState Bytes State)
    (q0 : Bytes) (hq : q0 ∈ D) : (⟨q0,hq⟩ : ↥D) ∈ callBlocked D s q0 := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr rfl)⟩

theorem effective_congr_at (ps : List (Bytes × State × Nat))
    (H H' : Bytes → State) (q : Bytes) (h : H q = H' q) :
    HonestCall.Rev2.effective ps H q = HonestCall.Rev2.effective ps H' q := by
  unfold HonestCall.Rev2.effective
  split
  · rfl
  · exact h

/-- This is the call-time effective anchor on each supported finite-table draw. -/
def callAnchor (D : Finset Bytes) (outside : Bytes → State)
    (s : HonestCall.Rev2.OracleState Bytes State) (q0 : Bytes) (H : ↥D → State) : State :=
  HonestCall.Rev2.effective s.patches (extendTable D outside H) q0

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
variable (D : Finset Bytes)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)

set_option hygiene false in
local notation "Seed" => ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint

/-- The anchor premise of the global mass theorem is now discharged. -/
theorem fixedAttemptSwap_callAnchor (outside : Bytes → State)
    (s : HonestCall.Rev2.OracleState Bytes State) (q0 : Bytes)
    (j : Fin PTOP.CallLawPivot.K) (H : ↥D → State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    callAnchor D outside s q0
      (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        D (callBlocked D s q0) cover j H tape).1 = callAnchor D outside s q0 H := by
  apply effective_congr_at
  by_cases hq : q0 ∈ D
  · simp only [extendTable, dif_pos hq]
    exact fixedAttemptSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
      D (callBlocked D s q0) cover j H tape ⟨q0,hq⟩ (callBlocked_anchor D s q0 hq)
  · simp only [extendTable, dif_neg hq]

/-- Concrete total coupling, with the old history and call-time anchor protected. -/
def callSwap (v : PublicView) (outside : Bytes → State)
    (s : HonestCall.Rev2.OracleState Bytes State) (q0 : Bytes) :
    AspisRR.RealSwap.CallDraw Bytes State Seed → AspisRR.RealSwap.CallDraw Bytes State Seed :=
  globalCallSwap pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D (callBlocked D s q0) cover v (callAnchor D outside s q0)

theorem callSwap_preserves_reads (v : PublicView) (outside : Bytes → State)
    (s : HonestCall.Rev2.OracleState Bytes State) (q0 : Bytes)
    (u : AspisRR.RealSwap.CallDraw Bytes State Seed) (q : Bytes) (o : HonestCall.Origin)
    (hread : (q,o) ∈ s.reads) :
    (callSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D cover v outside s q0 u).1 q = u.1 q :=
  globalCallSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D (callBlocked D s q0) cover v (callAnchor D outside s q0)
    s (fun p o h => callBlocked_read D s q0 p o h) u q o hread

theorem callSwap_mass (v : PublicView)
    (s : HonestCall.Rev2.OracleState Bytes State) (q0 : Bytes)
    (n : Nat) (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50) (k : Fin n)
    (ev : AspisRR.RealSwap.CallDraw Bytes State Seed → Prop) :
    (ManySpend.PublicCampaign.jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet k.val).mass
      (fun u => ev (callSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 D cover v rest.outside s q0 u)) =
    (ManySpend.PublicCampaign.jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet k.val).mass ev :=
  globalCallSwap_mass pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D (callBlocked D s q0) cover v (callAnchor D rest.outside s q0)
    (fixedAttemptSwap_callAnchor pivot g base words layout tower ext terminal queryPoint foldPoint
      D cover rest.outside s q0) n rest wallet k ev

theorem callSwap_readDetermined (v : PublicView) (outside : Bytes → State)
    (s : HonestCall.Rev2.OracleState Bytes State) (q0 : Bytes)
    (G : AspisRR.RealSwap.CallDraw Bytes State Seed → Prop)
    (hG : AspisRR.RealSwap.ReadDetermined s G) (u : AspisRR.RealSwap.CallDraw Bytes State Seed) :
    G (callSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D cover v outside s q0 u) ↔ G u :=
  globalCallSwap_readDetermined pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D (callBlocked D s q0) cover v (callAnchor D outside s q0)
    s (fun p o h => callBlocked_read D s q0 p o h) G hG u

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.callBlocked_read
#print axioms ManySpend.Rpl.callBlocked_patch
#print axioms ManySpend.Rpl.callBlocked_anchor
#print axioms ManySpend.Rpl.effective_congr_at
#print axioms ManySpend.Rpl.fixedAttemptSwap_callAnchor
#print axioms ManySpend.Rpl.callSwap_preserves_reads
#print axioms ManySpend.Rpl.callSwap_mass
#print axioms ManySpend.Rpl.callSwap_readDetermined
