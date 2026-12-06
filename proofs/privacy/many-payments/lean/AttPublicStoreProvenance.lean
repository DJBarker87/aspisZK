/- Attempt-count port of PublicStoreProvenance.lean at b9abdd62844.
Source SHA-256: 312621bc4a78314cff8a7d26b80c3dd5e43a3bcf3d80b96dde9e60ed18ac6d17.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicStoreProvenance
import AttSimAdapter
import PublicReservationProvenance
import PublicSimAdapter
noncomputable section
open Classical
namespace ManySpend.AttSampler
open ManySpend.PublicSampler hiding adapterResult adapterResult_reservations adapterResult_visible adapter_reply_patch_law callDraw_wire_observed callStore_extension observedWireReply simulateP wireReply
open ManySpend.AttSampler
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P
open PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P PTOP.ComposeStaged32P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.LocalReservation
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- Exact provenance of all retained reservations in the public draw, even
when its terminal observation erases the stopping index. -/
theorem callStore_extension {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : PVSim.Causal.Publication → Pi)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    ∃ extra, callStore pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 tape = v.walletLocal.store ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2 := by
  unfold callStore
  exact PublicStore.store_at_extension v pc pv _

/-- The actual adapter's nonces are the incoming store plus call-owned keys.
This is the local supplier for foreign-reservation removal; campaign reach
and the new seed's KeyClash projection remain separate bindings. -/
theorem adapterResult_reservations (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State) :
    ∃ extra, (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).2.nonces = st.nonces ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2 := by
  exact callStore_extension pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape

end ManySpend.AttSampler
end
#print axioms ManySpend.PublicStore.next_extension
#print axioms ManySpend.PublicStore.store_at_extension
#print axioms ManySpend.AttSampler.callStore_extension
#print axioms ManySpend.AttSampler.adapterResult_reservations
