import HonestCallProgrammedKeys
import ProgrammedAspisInstance
import AspisProductLaw
import ReservationCall
import HitInterfaceFindings

/-! Coordinate binding for the actual native and simulator sampler seeds.
Initial stores are retained; overlap with either initial store is charged.
No entropy, initial-store freshness or source randomness is inferred. -/
set_option autoImplicit false
namespace ManySpend.HybridKeys
open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP
open PVSim.Causal PVSim.Prelude

def coins (mode : Nat → World) (d : Draw Unit Bytes State Seed) (i : Nat) : PC50 :=
  match mode i with
  | .real => (d.samplerCoins i).privateCoins
  | .simulated => fun cn => (d.simSamplerCoins i).simulatorTape (.inr cn)

def batch (mode : Nat → World) (d : Draw Unit Bytes State Seed) (i : Nat) : List State :=
  List.ofFn (fun a : Fin PTOP.CallLawPivot.K => coins mode d i (a,.nonce))

def initial (real sim : WalletStore) (_ : Draw Unit Bytes State Seed) : List State :=
  real.nonces.map Prod.snd ++ sim.nonces.map Prod.snd

theorem mem_batch (mode : Nat → World) (d : Draw Unit Bytes State Seed) (i : Nat) (key : State) :
    key ∈ batch mode d i ↔ ∃ a : Fin PTOP.CallLawPivot.K, coins mode d i (a,.nonce) = key := by
  simp [batch, List.mem_ofFn]

theorem real_projection (mode : Nat → World) (d : Draw Unit Bytes State Seed) (i : Nat)
    (h : mode i = .real) (a : Fin PTOP.CallLawPivot.K) :
    coins mode d i (a,.nonce) = (coinsOf50 (d.samplerCoins i).privateCoins a).1 := by
  simp only [coins, h]
  rfl

theorem simulator_projection (mode : Nat → World) (d : Draw Unit Bytes State Seed) (i : Nat)
    (h : mode i = .simulated) (a : Fin PTOP.CallLawPivot.K) :
    coins mode d i (a,.nonce) =
      (coinsOf50 (fun cn => (d.simSamplerCoins i).simulatorTape (.inr cn)) a).1 := by
  simp only [coins, h]
  rfl

theorem initial_membership (real sim : WalletStore) (d : Draw Unit Bytes State Seed) (key : State) :
    key ∈ initial real sim d ↔ ManySpend2.Reservation.Duplicate key real.nonces ∨
      ManySpend2.Reservation.Duplicate key sim.nonces := by
  simp only [initial, List.mem_append, List.mem_map, ManySpend2.Reservation.Duplicate]

end ManySpend.HybridKeys
#print axioms ManySpend.HybridKeys.mem_batch
#print axioms ManySpend.HybridKeys.real_projection
#print axioms ManySpend.HybridKeys.simulator_projection
#print axioms ManySpend.HybridKeys.initial_membership
#print axioms ManySpend2.HitFindings.key_vector_counterexample
#print axioms ManySpend2.HitFindings.overlap_not_equality
