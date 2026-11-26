import AspisPrivacyCertificate63_64c
import AspisPrivacyCertificate63_64n

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- If AddressOnly selects the published nonce, every change of its value must
leave the old class. This is a necessary condition for the actual simulator,
not an assumed exclusion of the nonce. All local antecedents are named ADDED. -/
theorem selected_nonce_forces_class_change64 {C D Pi : Type} (s0 : CallInputs21 C D)
    (store : Store) (publish0 : Publication → Pi)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (address_only_added : AddressOnlyRemaining62 s0 store publish0
      (selectedCoins63 actual) (selectedSlots63 actual))
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Fin 8)
    (out : Pi × List (Bytes × State))
    (observed_added : (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 = some (.inr (some (k,out))))
    (member_added : Sum.inr (k,.nonce) ∈ actual x u) (a : State)
    (changed_added : a ≠ u (.inr (k,.nonce))) :
    classMap62 s0 store x u ≠ classMap62 s0 store x (Function.update u (.inr (k,.nonce)) a) := by
  intro same_class
  have output := addressOnly_update_output64 s0 store publish0 actual address_only_added
    x u (.inr (k,.nonce)) a member_added same_class
  have observed_v : (sim62 s0 store publish0 (sharedHash62 s0 store x)
      (Function.update u (.inr (k,.nonce)) a)).2 = some (.inr (some (k,out))) :=
    output.symm.trans observed_added
  have first := sim_nonce_observed64 s0 store publish0 x u k out observed_added
  have second := sim_nonce_observed64 s0 store publish0 x _ k out observed_v
  have eq : u (.inr (k,.nonce)) = a := by
    simpa only [Function.update_self] using Option.some.inj (first.symm.trans second)
  exact changed_added eq.symm

#print axioms selected_nonce_forces_class_change64
end PTOP.AspisPrivacyCertificate62
