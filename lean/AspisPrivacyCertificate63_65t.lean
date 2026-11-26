import AspisPrivacyCertificate63_65s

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

/-- The path consequence now explicitly requires both compared points in G.
All ADDED hypotheses are local construction or endpoint facts. -/
theorem addressOnly_good_length65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (address_only_good_added : AddressOnlyGood65 s0 store publish0 Dc
      (selectedCoins63 actual) (selectedSlots63 actual))
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (good_u_added : Good65 s0 store publish0 Dc x u)
    (good_v_added : Good65 s0 store publish0 Dc x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (rest_added : ∀ j, j ∉ actual x u → v j = u j) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1.length =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v).1.length := by
  have path := (address_only_good_added.1 x u v good_u_added good_v_added class_added
    (sameRest63 s0 store actual x u v rest_added)).2.1
  have length := congrArg Prod.fst path
  simpa only [AspisRR.Round150.pathShape,hitCode_run62] using length

/-- The consumption half of AddressOnlyGood is already supplied for the
candidate, without any assumption on G. This does not assert output blindness. -/
theorem consumedInventory_good_consumed65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (_good_added : Good65 s0 store publish0 Dc x u) (i : Nat)
    (selected_added : i ∈ selectedSlots63 (consumedInventory64 s0 store publish0) x u) :
    tapeConsumed64 s0 store publish0 x u i :=
  consumedInventory_consumed64 s0 store publish0 x u i selected_added

#print axioms addressOnly_good_length65
#print axioms consumedInventory_good_consumed65
end PTOP.AspisPrivacyCertificate62
