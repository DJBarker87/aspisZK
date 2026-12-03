import MultiLaw
import PublicCampaignKeys
import PublicSeedKeyLaw

noncomputable section
open Classical
namespace ManySpend.MultiKeys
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

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

open HonestCall HonestCall.Rev2 ManySpend.FiniteLaw ManySpend.PublicSampler
open ManySpend.LocalReservation
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)
open ManySpend.MultiCampaign
local notation "Wire" => ManySpend2.AspisPublication.Publication

def coins (mode : Nat → World)
    (d : Draw Unit Bytes State (Multi.TableSeed P)) (i : Nat) : PC50 :=
  match mode i with
  | .real => (d.samplerCoins i).realCoins
  | .simulated => (d.simSamplerCoins i).simCoins

def batch (mode : Nat → World)
    (d : Draw Unit Bytes State (Multi.TableSeed P)) (i : Nat) : List State :=
  List.ofFn (fun a : Fin PTOP.CallLawPivot.K =>
    coins P mode d i (a,.nonce))

def initial (real sim : WalletStore)
    (_ : Draw Unit Bytes State (Multi.TableSeed P)) : List State :=
  real.nonces.map Prod.snd ++ sim.nonces.map Prod.snd

theorem mem_batch (mode : Nat → World)
    (d : Draw Unit Bytes State (Multi.TableSeed P))
    (i : Nat) (key : State) :
    key ∈ batch P mode d i ↔
      SelectedKeys (coins P mode d i) key := by
  simp only [batch,List.mem_ofFn,SelectedKeys]

theorem real_projection (mode : Nat → World)
    (d : Draw Unit Bytes State (Multi.TableSeed P))
    (i : Nat) (h : mode i = .real) (a : Fin PTOP.CallLawPivot.K) :
    coins P mode d i (a,.nonce) =
      (coinsOf50 (d.samplerCoins i).realCoins a).1 := by
  simp only [coins,h]
  rfl

theorem simulator_projection (mode : Nat → World)
    (d : Draw Unit Bytes State (Multi.TableSeed P))
    (i : Nat) (h : mode i = .simulated) (a : Fin PTOP.CallLawPivot.K) :
    coins P mode d i (a,.nonce) =
      (coinsOf50 (d.simSamplerCoins i).simCoins a).1 := by
  simp only [coins,h]
  rfl

theorem initial_membership (real sim : WalletStore)
    (d : Draw Unit Bytes State (Multi.TableSeed P)) (key : State) :
    key ∈ initial P real sim d ↔
      ManySpend2.Reservation.Duplicate key real.nonces ∨ ManySpend2.Reservation.Duplicate key sim.nonces := by
  simp only [initial,List.mem_append,List.mem_map,ManySpend2.Reservation.Duplicate]

/-- Coordinate KeyClash for the NEW seed/provider supplies the exact foreign
key disjointness needed by both store couplings. Reached provenance is explicit;
no source of reservations or initial-store independence is silently assumed. -/
theorem off_keyClash_foreign (mode : Nat → World)
    (d : Draw Unit Bytes State (Multi.TableSeed P))
    (k : Nat) (real sim : WalletStore)
    (log : Log (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
      (Q := Bytes) (A := State) (Ctx := Unit)) (foreign : Store)
    (origin : ∀ e ∈ foreign,
      e.2 ∈ initial P real sim d ∨
      ∃ j r x, j ≠ k ∧ Entry.event (.request j r x) ∈ log ∧
        e.2 ∈ batch P mode d j)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (batch P mode)
      (initial P real sim) k d log) :
    ∀ e ∈ foreign, ¬ SelectedKeys
      (coins P mode d k) e.2 := by
  intro e he hs
  apply off
  exact ⟨e.2,(mem_batch P mode d k e.2).mpr hs,
    origin e he⟩

end ManySpend.MultiKeys

namespace ManySpend.MultiCampaign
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

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

open HonestCall HonestCall.Rev2 ManySpend.FiniteLaw ManySpend.PublicSampler
open ManySpend.LocalReservation
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)
local notation "Wire" => ManySpend2.AspisPublication.Publication

def nonceCoordinate (world : World) (a : Fin PTOP.CallLawPivot.K) (z : Multi.TableSeed P) : State :=
  match world with
  | .real => z.realCoins (a,.nonce)
  | .simulated => z.simCoins (a,.nonce)

/-- The public tapes do not affect either common wallet marginal. -/
theorem seed_nonce (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (world : World) (a : Fin PTOP.CallLawPivot.K) (value : State) :
    expectation (Multi.tableSeedLaw P (PublicCampaign.walletLaw mu nu keys))
      (fun z => indicator (nonceCoordinate P world a z = value)) = nu (a,.nonce) value := by
  cases world <;>
    simp only [Multi.tableSeedLaw,expectation_bind,expectation_push,nonceCoordinate,expectation_const] <;>
    exact PublicCampaign.wallet_nonce mu nu keys a value

theorem seed_nonce_bound (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (world : World) (a : Fin PTOP.CallLawPivot.K) (value : State) :
    expectation (Multi.tableSeedLaw P (PublicCampaign.walletLaw mu nu keys))
      (fun z => indicator (nonceCoordinate P world a z = value)) ≤ 1 / (2 : ℚ)^190 := by
  rw [seed_nonce]
  exact keys.keyBound (a,.nonce) rfl value

end ManySpend.MultiCampaign
end
#print axioms ManySpend.MultiKeys.mem_batch
#print axioms ManySpend.MultiKeys.off_keyClash_foreign
#print axioms ManySpend.MultiCampaign.seed_nonce
#print axioms ManySpend.MultiCampaign.seed_nonce_bound
