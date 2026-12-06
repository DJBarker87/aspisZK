import AspisPrivacyCertificate63_65al

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- AddressOnly's entire consumption clause at the provenance inventory,
including points outside G. selected_added is the local membership input. -/
theorem roleInventory_consumed65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (j : Nat)
    (selected_added : j ∈ selectedSlots63 (roleInventory65 s0 store publish0) x u) :
    tapeConsumed64 s0 store publish0 x u j := by
  obtain ⟨bound,selected⟩ := selected_added
  obtain ⟨a,hidden,window,producer⟩ := (Finset.mem_filter.mp selected).2
  exact source_producer_consumed65 s0 store publish0 x u (u (.inl ⟨j,bound⟩)) ⟨j,bound⟩ producer

/-- The original coordinate census applies at the same actual inventory.
Both ADDED count inputs are retained classification hypotheses. -/
theorem roleInventory_inventory65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (isKey : CoinCoord50 → Prop) (k : Nat)
    (nonkey_count_added : ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬isKey cn)).card ≤ 256)
    (key_count_added : ((Finset.univ : Finset CoinCoord50).filter isKey).card ≤ k) :
    InventoryRemaining62 s0 store (roleInventory65 s0 store publish0) isKey k :=
  inventory63 s0 store _ isKey k nonkey_count_added key_count_added

#print axioms roleInventory_consumed65
#print axioms roleInventory_inventory65
end PTOP.AspisPrivacyCertificate62
