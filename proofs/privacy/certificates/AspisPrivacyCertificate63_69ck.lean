import AspisPrivacyCertificate63_69cj
import AspisPrivacyCertificate63_69al

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Every reached precommit of an attempt which does not itself publish is
hidden, even when another attempt publishes. ADDED facts name the native
precheck, distinct keys, reach, entropy and this index condition. -/
theorem other_precommit_hidden69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (target : Store) (sec : Secrets) (precheck_added : publicPrecheck21 s0 = true)
    (distinct_added : NonceDistinct65 (jointCoins62 u))
    (reached_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target)
    (entropy_added : getSecrets ((withCoins50 s0 (jointCoins62 u)).data k.val).coins
      ((withCoins50 s0 (jointCoins62 u)).data k.val).available = .ok sec)
    (notpublished_added : ∀ p, (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published k.val p) :
    hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
      (ExtraFrame.precommit s0.publicInput.pubBytes s0.variant
        (answer (nativeHash68 s0 store x u) (.statement s0.publicInput.pubBytes)) sec.nonce).address := by
  have nonshared_added := precommit_ne_statement64 s0.publicInput.pubBytes s0.variant
    (answer (nativeHash68 s0 store x u) (.statement s0.publicInput.pubBytes)) sec.nonce
  refine ⟨nonshared_added,?_,?_⟩
  · simp only [AspisRR.Round139.freshCache,if_neg nonshared_added]
    exact (AspisRR.Round147.cache_domain _ _).mpr
      ⟨_,reached_precommit_log69 s0 store publish0 x u k target sec precheck_added reached_added entropy_added⟩
  · exact other_precommit_absent_output69 s0 store publish0 x u k sec
      (Bool.and_eq_true_iff.mp precheck_added).2 distinct_added entropy_added notpublished_added

#print axioms other_precommit_hidden69
end PTOP.AspisPrivacyCertificate62
