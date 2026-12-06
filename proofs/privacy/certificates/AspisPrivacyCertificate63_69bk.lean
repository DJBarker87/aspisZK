import AspisPrivacyCertificate63_69bh
import AspisPrivacyCertificate63_69bc

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Fill closure selects a non-nonce block only after native material entry.
The original role and threaded store are retained. The only ADDED fact is
membership in the fixed common inventory; Good is unnecessary. -/
theorem common_fill_material69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Fin 8)
    (selected_added : Sum.inr (k,CoinField50.root 0) ∈ commonInventory69 s0 store publish0 x u) :
    ∃ target, Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target ∧
      Nonempty (MaterialEntry35 (nativeHash68 s0 store x u)
        (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) s0.publicInput) := by
  obtain ⟨field,non_nonce_added,source_added⟩ := (closed_root69 _ k 0).mp selected_added
  obtain ⟨a,hidden_added,origin_added,tag_added⟩ := (Finset.mem_filter.mp source_added).2
  exact coin_non_nonce_material69 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u))
    store a (u (.inr (k,field))) k field origin_added.2 non_nonce_added

#print axioms common_fill_material69
end PTOP.AspisPrivacyCertificate62
