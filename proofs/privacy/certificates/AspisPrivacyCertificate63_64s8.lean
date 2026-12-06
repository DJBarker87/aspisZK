import AspisPrivacyCertificate63_64s7
import AspisPrivacyCertificate56gP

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

/-- The precommit is genuinely hidden in the actual reservation run. -/
theorem reservation_precommit_hidden64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (sec : Secrets)
    (precheck_added : publicPrecheck21 s0 = true)
    (entropy_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
      (ExtraFrame.precommit s0.publicInput.pubBytes s0.variant
        (sharedHash62 s0 store x s0.publicInput.pubBytes) sec.nonce).address := by
  have ne := precommit_ne_statement64 s0.publicInput.pubBytes s0.variant
    (sharedHash62 s0 store x s0.publicInput.pubBytes) sec.nonce
  unfold hiddenRead64
  rw [sim_reservation64 s0 store publish0 x u sec precheck_added entropy_added reserved_added]
  refine ⟨ne,?_,?_⟩
  · simp only [AspisRR.Round139.freshCache,if_neg ne]
    exact (AspisRR.Round147.cache_domain _ _).mpr ⟨u (.inl 1),by simp⟩
  · simp only [outputReads62,List.not_mem_nil,false_implies,implies_true]

/-- Accidental equality selects even an unused coin in this concrete branch.
ADDED coincidence_added names that equality, not an independence hypothesis. -/
theorem reservation_coincidence_selected64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (sec : Secrets) (cn : CoinCoord50)
    (precheck_added : publicPrecheck21 s0 = true)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (entropy_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce)
    (coincidence_added : u (.inr cn) = sec.nonce) :
    Sum.inr cn ∈ consumedInventory64 s0 store publish0 x u := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,True.intro⟩
  refine ⟨_,reservation_precommit_hidden64 s0 store publish0 x u sec precheck_added entropy_added reserved_added,?_⟩
  simp only [windows57]
  rw [windows56_frame s0.publicInput guard_added (.precommit s0.publicInput.pubBytes s0.variant
    (sharedHash62 s0 store x s0.publicInput.pubBytes) sec.nonce) rfl]
  change u (.inr cn) ∈ [sec.nonce]
  exact List.mem_singleton.mpr coincidence_added

/-- Refutation of the value-matching candidate on every such admitted
reservation input. The run- and class-invariance obligations are discharged
from the actual code; no counterexample to a different inventory is asserted. -/
theorem consumedInventory_not_stable_reservation64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (sec : Secrets) (cn : CoinCoord50)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (precheck_added : publicPrecheck21 s0 = true)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (entropy_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce)
    (coincidence_added : u (.inr cn) = sec.nonce)
    (later_added : cn.1 ≠ 0) :
    ¬StableRemaining62 s0 store (consumedInventory64 s0 store publish0) ext := by
  apply unused_coin_obstructs_stable_consumed64 s0 store publish0 ext x u cn
    (reservation_coincidence_selected64 s0 store publish0 x u sec cn precheck_added guard_added
      entropy_added reserved_added coincidence_added)
  · intro z
    exact (later_coin_reservation_invariant64 s0 store publish0 x u sec cn precheck_added entropy_added
      reserved_added later_added z).1
  · intro z
    exact (later_coin_reservation_invariant64 s0 store publish0 x u sec cn precheck_added entropy_added
      reserved_added later_added z).2

#print axioms reservation_precommit_hidden64
#print axioms reservation_coincidence_selected64
#print axioms consumedInventory_not_stable_reservation64
end PTOP.AspisPrivacyCertificate62
