import AspisPrivacyCertificate63_69ck
import AspisPrivacyCertificate63_69an

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Exact nonce selection on EVERY distinct-key native branch: reached
entropy success, except the published attempt itself. ADDED facts are
public precheck and distinct keys; no Good, stability or output equality
premise is used. -/
theorem nonce_iff_live_unpublished69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (precheck_added : publicPrecheck21 s0 = true)
    (distinct_added : NonceDistinct65 (jointCoins62 u)) :
    Sum.inr (k,CoinField50.nonce) ∈ commonInventory69 s0 store publish0 x u ↔
      (∃ target sec, Reached35 (nativeHash68 s0 store x u)
        (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target ∧
        getSecrets ((withCoins50 s0 (jointCoins62 u)).data k.val).coins
          ((withCoins50 s0 (jointCoins62 u)).data k.val).available = .ok sec) ∧
      (∀ p, (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published k.val p) := by
  constructor
  · intro selected_added
    refine ⟨common_coin_live69 s0 store publish0 x u k .nonce selected_added,?_⟩
    intro p published_added
    exact published_nonce_unselected69 s0 store publish0 x u k p published_added selected_added
  · rintro ⟨⟨target,sec,reached_added,entropy_added⟩,notpublished_added⟩
    exact hidden_precommit_nonce_selected69 s0 store publish0 x u k target sec
      (Bool.and_eq_true_iff.mp precheck_added).2 reached_added entropy_added
      (other_precommit_hidden69 s0 store publish0 x u k target sec precheck_added distinct_added
        reached_added entropy_added notpublished_added)

#print axioms nonce_iff_live_unpublished69
end PTOP.AspisPrivacyCertificate62
