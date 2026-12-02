import AspisPrivacyCertificate63_69co
import AspisPrivacyCertificate63_65aq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35

/-- Exact tape selection for the fixed inventory. ADDED membership facts
are local; this exposes the genuine producer and excludes coin origins. -/
theorem common_tape_selected_iff69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (i : Fin 28423216) :
    Sum.inl i ∈ commonInventory69 s0 store publish0 x u ↔
      SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i ∧
      ∃ a, hiddenRead64 s0.publicInput.pubBytes
        (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a ∧
        u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length a ∧
        ¬∃ cn, CoinReadOrigin65 (nativeHash68 s0 store x u)
          (withCoins50 s0 (jointCoins62 u)) store a (u (.inl i)) cn := by
  change Sum.inl i ∈ coinFillClosure65 (taggedRoleInventory65 s0 store publish0 x u) ↔ _
  rw [coinFillClosure_tape65]
  constructor
  · intro selected_added
    obtain ⟨a,hidden_added,origin_added⟩ := (Finset.mem_filter.mp selected_added).2
    change (u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length a ∧ _) ∧ _ at origin_added
    exact ⟨origin_added.1.2,a,hidden_added,origin_added.1.1,origin_added.2⟩
  · rintro ⟨producer_added,a,hidden_added,window_added,tag_added⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,hidden_added,⟨window_added,producer_added⟩,tag_added⟩

#print axioms common_tape_selected_iff69
end PTOP.AspisPrivacyCertificate62
