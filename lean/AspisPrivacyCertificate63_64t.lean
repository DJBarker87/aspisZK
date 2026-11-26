import AspisPrivacyCertificate63_64s9
import AspisPrivacyCertificate63_64k

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate56gP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Source provenance of a first-attempt reservation precommit: nonce zero,
with no accidental value-matched coordinate. Coverage is proved separately. -/
def reservationInventory64 {C D : Type} (s0 : CallInputs21 C D) (store : Store) :
    (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57 :=
  fun _ _ => {Sum.inr (0,.nonce)}

def reservationExtension64 {C D : Type} (s0 : CallInputs21 C D) (store : Store) :
    (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57 :=
  fun _ _ _ => {Sum.inr (0,.nonce)}

/-- This provenance inventory really has a stable extension, on every class.
This alone does not assert cover or AddressOnly on other execution branches. -/
theorem stable_reservationInventory64 {C D : Type} (s0 : CallInputs21 C D) (store : Store) :
    StableRemaining62 s0 store (reservationInventory64 s0 store) (reservationExtension64 s0 store) := by
  exact ⟨fun _ _ _ _ _ _ => rfl,fun _ _ => rfl⟩

/-- A reservation stop has exactly one hidden address, its precommit. -/
theorem hidden_reservation_eq64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (sec : Secrets)
    (precheck_added : publicPrecheck21 s0 = true)
    (entropy_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) (a : Bytes)
    (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a) :
    a = (ExtraFrame.precommit s0.publicInput.pubBytes s0.variant
      (sharedHash62 s0 store x s0.publicInput.pubBytes) sec.nonce).address := by
  obtain ⟨v,mem⟩ := hidden_log_mem64 _ _ _ hidden_added
  rw [sim_reservation64 s0 store publish0 x u sec precheck_added entropy_added reserved_added] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with hp | ha
  · exact (hidden_added.1 hp.1).elim
  · exact ha.1

/-- Cover by the actual source nonce on this stopping branch. The selected
set is stable and contains no unused later-attempt coordinates. -/
theorem cover_reservationInventory64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (sec : Secrets)
    (precheck_added : publicPrecheck21 s0 = true)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (entropy_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) (a : Bytes)
    (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a) :
    ∃ j ∈ reservationInventory64 s0 store x u,
      u j ∈ windows57 s0.publicInput.pubBytes.length j a := by
  rw [hidden_reservation_eq64 s0 store publish0 x u sec precheck_added entropy_added reserved_added a hidden_added]
  refine ⟨.inr (0,.nonce),Finset.mem_singleton_self _,?_⟩
  simp only [windows57]
  rw [windows56_frame s0.publicInput guard_added (.precommit s0.publicInput.pubBytes s0.variant
    (sharedHash62 s0 store x s0.publicInput.pubBytes) sec.nonce) rfl]
  have fields := get_secrets_fields50 _ _ sec entropy_added
  change u (.inr (0,.nonce)) ∈ [sec.nonce]
  exact List.mem_singleton.mpr fields.1.symm

#print axioms stable_reservationInventory64
#print axioms hidden_reservation_eq64
#print axioms cover_reservationInventory64
end PTOP.AspisPrivacyCertificate62
