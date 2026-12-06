/- Attempt-count port of PublicAdapterRelation.lean at b9abdd62844.
Source SHA-256: 453d01c30d8898e1cf9122c77072f4bd8c824f9697cc54741c6fbcfca6b0ff85.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicAdapterRelation
import AttPublicAdapterStoreCoupling
import AttSimAdapter
import PublicAdapterStoreCoupling
import ReservationRelationAppend
import PublicSimAdapter
noncomputable section
open Classical
namespace ManySpend.AttSampler
open ManySpend.PublicSampler hiding adapterResult adapterResult_visible adapter_common_extension adapter_relation adapter_reply_patch_law adapter_visible_same_at callDraw_wire_observed observedWireReply simulateP wireReply
open ManySpend.AttSampler
open V1Close PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.AspisPrivacyCertificate50P
open PTOP.ComposeChallenge40P PTOP.ProtocolRecords PTOP.SpecAttemptPivot
open PTOP.LateRowsPivot PTOP.T1AssemblyPivot
open ManySpend.LocalReservation ManySpend.PublicStore
attribute [local irreducible] Finset.univ callExpectation callDraw callStore

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

open PTOP.AspisPrivacyCertificate62

/-- A later call preserves a relation on all keys it may use. Taking keys
to be the complement of the selected call's coordinates is the invariant for
the common simulated suffix. The fresh call can fail or exhaust. -/
theorem adapter_relation
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (x : AspisRR.Public) (st ss : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (keys : State → Prop) (same : SameAt keys st.nonces ss.nonces)
    (used : ∀ n, SelectedKeys pc n → keys n)
    (hav : available x st = available x ss) :
    let left := adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig
    let right := adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x ss pc tape dig
    left.1 = right.1 ∧ SameAt keys left.2.nonces right.2.nonces := by
  dsimp only
  have selected := sameAt_mono same used
  refine ⟨adapter_visible_same_at pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant available serialize x st ss pc tape dig hav selected,?_⟩
  obtain ⟨extra,left,right,_⟩ := adapter_common_extension pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant available serialize x st ss pc tape dig hav selected
  rw [left,right]
  exact sameAt_append_common keys st.nonces ss.nonces extra same

end ManySpend.AttSampler
end
#print axioms ManySpend.AttSampler.adapter_relation
