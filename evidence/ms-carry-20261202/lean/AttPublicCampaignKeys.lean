/- Attempt-count port of PublicCampaignKeys.lean at b9abdd62844.
Source SHA-256: 20654550b341ca27a21269ef35aa254c750f9828211b188170d803d09a356b6a.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicCampaignKeys
import PublicCampaignSeed
import ReservationLocalForeign

noncomputable section
open Classical
namespace ManySpend.AttPublicKeys
open ManySpend.PublicKeys hiding batch coins initial initial_membership mem_batch off_keyClash_foreign real_projection simulator_projection
open ManySpend.AttPublicKeys
open V1Close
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

open ManySpend.PublicSampler hiding adapterResult adapterResult_visible adapter_reply_patch_law callDraw_wire_observed observedWireReply simulateP wireReply
open ManySpend.AttSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate62

open  ManySpend.LocalReservation
open ManySpend.PublicProvider
open ManySpend.AttProvider

def coins (mode : Nat → World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) (i : Nat) : PC50 :=
  match mode i with
  | .real => (d.samplerCoins i).realCoins
  | .simulated => (d.simSamplerCoins i).simCoins

def batch (mode : Nat → World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) (i : Nat) : List State :=
  List.ofFn (fun a : Fin PTOP.CallLawPivot.K =>
    coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d i (a,.nonce))

def initial (real sim : WalletStore)
    (_ : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) : List State :=
  real.nonces.map Prod.snd ++ sim.nonces.map Prod.snd

theorem mem_batch (mode : Nat → World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (i : Nat) (key : State) :
    key ∈ batch pivot g base words layout tower ext terminal queryPoint foldPoint mode d i ↔
      SelectedKeys (coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d i) key := by
  simp only [batch,List.mem_ofFn,SelectedKeys]

theorem real_projection (mode : Nat → World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (i : Nat) (h : mode i = .real) (a : Fin PTOP.CallLawPivot.K) :
    coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d i (a,.nonce) =
      (coinsOf50 (d.samplerCoins i).realCoins a).1 := by
  simp only [coins,h]
  rfl

theorem simulator_projection (mode : Nat → World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (i : Nat) (h : mode i = .simulated) (a : Fin PTOP.CallLawPivot.K) :
    coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d i (a,.nonce) =
      (coinsOf50 (d.simSamplerCoins i).simCoins a).1 := by
  simp only [coins,h]
  rfl

theorem initial_membership (real sim : WalletStore)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) (key : State) :
    key ∈ initial pivot g base words layout tower ext terminal queryPoint foldPoint real sim d ↔
      ManySpend2.Reservation.Duplicate key real.nonces ∨ ManySpend2.Reservation.Duplicate key sim.nonces := by
  simp only [initial,List.mem_append,List.mem_map,ManySpend2.Reservation.Duplicate]

/-- Coordinate KeyClash for the NEW seed/provider supplies the exact foreign
key disjointness needed by both store couplings. Reached provenance is explicit;
no source of reservations or initial-store independence is silently assumed. -/
theorem off_keyClash_foreign (mode : Nat → World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (k : Nat) (real sim : WalletStore)
    (log : Log (Public := AspisRR.Public) (Request := Request) (Publication := ManySpend.AttSampler.Wire)
      (Q := Bytes) (A := State) (Ctx := Unit)) (foreign : Store)
    (origin : ∀ e ∈ foreign,
      e.2 ∈ initial pivot g base words layout tower ext terminal queryPoint foldPoint real sim d ∨
      ∃ j r x, j ≠ k ∧ Entry.event (.request j r x) ∈ log ∧
        e.2 ∈ batch pivot g base words layout tower ext terminal queryPoint foldPoint mode d j)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (batch pivot g base words layout tower ext terminal queryPoint foldPoint mode)
      (initial pivot g base words layout tower ext terminal queryPoint foldPoint real sim) k d log) :
    ∀ e ∈ foreign, ¬ SelectedKeys
      (coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k) e.2 := by
  intro e he hs
  apply off
  exact ⟨e.2,(mem_batch pivot g base words layout tower ext terminal queryPoint foldPoint mode d k e.2).mpr hs,
    origin e he⟩

end Simulator
end ManySpend.AttPublicKeys
end
#print axioms ManySpend.AttPublicKeys.mem_batch
#print axioms ManySpend.AttPublicKeys.real_projection
#print axioms ManySpend.AttPublicKeys.simulator_projection
#print axioms ManySpend.AttPublicKeys.initial_membership
#print axioms ManySpend.AttPublicKeys.off_keyClash_foreign
