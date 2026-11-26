import AspisPrivacyCertificate63_69al
import AspisPrivacyCertificate63_69am

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate56gP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62

/-- Every hidden actual precommit selects its own nonce in the FIXED
common inventory. The source coordinate and address window are supplied,
not assumed as an arbitrary selected-coordinate premise. -/
theorem hidden_precommit_nonce_selected69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (target : Store) (sec : Secrets)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target)
    (entropy_added : getSecrets ((withCoins50 s0 (jointCoins62 u)).data k.val).coins
      ((withCoins50 s0 (jointCoins62 u)).data k.val).available = .ok sec)
    (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
      (ExtraFrame.precommit s0.publicInput.pubBytes s0.variant
        (answer (nativeHash68 s0 store x u) (.statement s0.publicInput.pubBytes)) sec.nonce).address) :
    Sum.inr (k,CoinField50.nonce) ∈ commonInventory69 s0 store publish0 x u := by
  have origin_added := reached_nonce_origin69 (nativeHash68 s0 store x u)
    (withCoins50 s0 (jointCoins62 u)) store k target sec reached_added entropy_added
  have value_added := coin_read_coordinate65 (nativeHash68 s0 store x u) s0 store u _ _ _ origin_added
  apply coinFillClosure_subset65
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hidden_added,?_,True.intro⟩
  refine ⟨?_,?_⟩
  · change u (.inr (k,.nonce)) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length _
    rw [value_added]
    exact precommit_nonce_window69 _ _ _ _ guard_added
  · change CoinReadOrigin65 (nativeHash68 s0 store x u) _ _ _ (u (.inr (k,.nonce))) _
    rw [value_added]
    exact origin_added

#print axioms hidden_precommit_nonce_selected69
end PTOP.AspisPrivacyCertificate62
