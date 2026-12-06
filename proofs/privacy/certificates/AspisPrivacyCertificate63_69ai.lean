import AspisPrivacyCertificate63_69ab

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Successful entropy always produces the precommit read, including a
reservation terminal. The sole ADDED fact is the local entropy result. -/
theorem prelude_precommit_member69 (H : Hash) (st : Statement) (w : Witness)
    (coins : Coins) (enc : Encoder) (available : Fin 16 → Bool) (store : Store)
    (sec : Secrets) (entropy_added : getSecrets coins available = .ok sec) :
    ExtraFrame.precommit st.pub.pubBytes st.variant (answer H (.statement st.pub.pubBytes)) sec.nonce ∈
      (prelude st w coins H enc available store).trace := by
  unfold prelude
  rw [entropy_added]
  dsimp only
  split
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The actual precommit supplies a nonce origin for EVERY reached attempt
with successful entropy. No publication or collision hypothesis is required. -/
theorem reached_nonce_origin69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (k : Fin 8) (target : Store) (sec : Secrets)
    (reached_added : Reached35 H s 8 0 store k.val target)
    (entropy_added : getSecrets (s.data k.val).coins (s.data k.val).available = .ok sec) :
    CoinReadOrigin65 H s store
      (ExtraFrame.precommit s.publicInput.pubBytes s.variant
        (answer H (.statement s.publicInput.pubBytes)) sec.nonce).address sec.nonce (k,.nonce) := by
  obtain ⟨i,fill_added,_,_,_⟩ := getSecrets_exact_fill65 _ _ sec entropy_added
  apply CoinReadOrigin65.prelude
  refine ⟨target,sec,_,.nonce,i,reached_added,entropy_added,fill_added,?_,rfl,rfl,rfl,rfl⟩
  exact prelude_precommit_member69 H _ _ _ _ _ _ sec entropy_added

#print axioms prelude_precommit_member69
#print axioms reached_nonce_origin69
end PTOP.AspisPrivacyCertificate62
