import AspisPrivacyCertificate63s

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Empty inventory for branches with no hidden reads. Coverage is separate. -/
def emptyInventory64 {C D : Type} (s0 : CallInputs21 C D) (store : Store) :
    (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57 := fun _ _ => ∅

def emptyExtension64 {C D : Type} (s0 : CallInputs21 C D) (store : Store) :
    (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57 := fun _ _ _ => ∅

/-- An empty branch's extension is stable on every class. -/
theorem stable_empty64 {C D : Type} (s0 : CallInputs21 C D) (store : Store) :
    StableRemaining62 s0 store (emptyInventory64 s0 store) (emptyExtension64 s0 store) := by
  constructor
  · intro x l u j member_added a
    rfl
  · intro x u; rfl

/-- AddressOnly at the empty selection follows from literal input equality.
This theorem supplies no cover of a nonempty hidden cache. -/
theorem addressOnly_empty64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) :
    AddressOnlyRemaining62 s0 store publish0
      (selectedCoins63 (emptyInventory64 s0 store)) (selectedSlots63 (emptyInventory64 s0 store)) := by
  constructor
  · intro x u v class_added rest_added safe_u_added safe_v_added
    have hc : jointCoins62 u = jointCoins62 v := by
      funext cn
      exact rest_added.1 cn (by simp [selectedCoins63,emptyInventory64])
    have ht : tapeOf58 u = tapeOf58 v := by
      funext i
      exact rest_added.2 i (by simp [selectedSlots63,emptyInventory64])
    dsimp only
    rw [hc,ht]
    exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  · intro x u i selected_added
    simp [selectedSlots63,emptyInventory64] at selected_added

#print axioms stable_empty64
#print axioms addressOnly_empty64
end PTOP.AspisPrivacyCertificate62
