import AspisPrivacyCertificate63_69an

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62

/-- Exact nonce selection on EVERY nonpublishing call: precisely reached
entropy-successful attempts. Public precheck and the native nonpublication
branch are the only ADDED facts; Good and class equality are not assumed. -/
theorem nonpublished_nonce_iff_live69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (precheck_added : publicPrecheck21 s0 = true)
    (nonpublished_added : ∀ j p, (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published j p) :
    Sum.inr (k,CoinField50.nonce) ∈ commonInventory69 s0 store publish0 x u ↔
      ∃ target sec, Reached35 (nativeHash68 s0 store x u)
        (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target ∧
        getSecrets ((withCoins50 s0 (jointCoins62 u)).data k.val).coins
          ((withCoins50 s0 (jointCoins62 u)).data k.val).available = .ok sec := by
  constructor
  · exact common_coin_live69 s0 store publish0 x u k .nonce
  · rintro ⟨target,sec,reached_added,entropy_added⟩
    have read_added := reached_precommit_log69 s0 store publish0 x u k target sec
      precheck_added reached_added entropy_added
    have hidden_added := nonpublished_read_hidden69 s0 store publish0 x u _ _
      (precommit_ne_statement64 _ _ _ _) read_added nonpublished_added
    exact hidden_precommit_nonce_selected69 s0 store publish0 x u k target sec
      (Bool.and_eq_true_iff.mp precheck_added).2 reached_added entropy_added hidden_added

/-- On a nonpublishing call, selecting any coin of an attempt forces selection
of its nonce. ADDED facts are precheck, nonpublication and selected membership. -/
theorem nonpublished_selected_coin_nonce69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (field : CoinField50) (precheck_added : publicPrecheck21 s0 = true)
    (nonpublished_added : ∀ j p, (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published j p)
    (selected_added : Sum.inr (k,field) ∈ commonInventory69 s0 store publish0 x u) :
    Sum.inr (k,CoinField50.nonce) ∈ commonInventory69 s0 store publish0 x u :=
  (nonpublished_nonce_iff_live69 s0 store publish0 x u k precheck_added nonpublished_added).mpr
    (common_coin_live69 s0 store publish0 x u k field selected_added)

#print axioms nonpublished_nonce_iff_live69
#print axioms nonpublished_selected_coin_nonce69
end PTOP.AspisPrivacyCertificate62
