import R2LEffectsHistory

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- All context guards are retained. A returning reserve/build has zero or one
record; material errors after reservation retain that record and partial state. -/
theorem forest_history_progress {F File Err Kind H : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (secret : StateOnlyAttemptSecrets) (hash : H) (binding : Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (initial : LedgerModelState F Err Kind) :
    EffectReturns (fun pair => LedgerProgress fs initial pair.2 1)
      (StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
        digest (ledgerModelStore fs) secret hash binding context initial) := by
  unfold StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
  apply effect_returns_bind_all
  intro guard
  cases guard <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true]
  · split
    · exact effect_returns_ok _ _ (ledger_progress_refl fs initial 1)
    · split
      · exact effect_returns_ok _ _ (ledger_progress_refl fs initial 1)
      · apply effect_returns_bind
        rintro ⟨reserved,next⟩ returned
        have progress := ledger_callback_progress fs initial context.statement_digest context.mask_nonce
          (reserved,next) returned
        simp only [Aeneas.Std.uncurry]
        repeat' (first
          | (with_reducible apply effect_returns_ok; exact progress)
          | (with_reducible apply effect_returns_bind_all; intro x)
          | (simp only [Aeneas.Std.uncurry,bind_ok,bind_tc_eq])
          | split)
  · exact effect_returns_ok _ _ (ledger_progress_refl fs initial 1)

end PTOP.R2L
end
