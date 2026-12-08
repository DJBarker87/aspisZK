import R2LEffectsHistoryAttempt

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The public-byte/hash prefix creates no reservation. Every returning timed
attempt retains zero or one recorded reservation, including all local errors. -/
theorem timed_history_progress {F File Err Kind H C : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (checkInst : prover.AttemptCheck C)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation) (variant : transport.Variant)
    (secret : StateOnlyAttemptSecrets) (hash : H)
    (initial : LedgerModelState F Err Kind) (check : C) :
    EffectReturns (fun triple => LedgerProgress fs initial triple.2.1 1)
      (prover.prove_masked_attempt_timed_with_digest digest (ledgerModelStore fs)
        checkInst pub compiled variant hash secret initial check) := by
  unfold prover.prove_masked_attempt_timed_with_digest
  repeat' (first
    | (with_reducible apply attempt_history_progress)
    | (with_reducible apply effect_returns_ok; exact ledger_progress_refl fs initial 1)
    | (with_reducible apply effect_returns_bind_all; intro x)
    | (simp only [Aeneas.Std.uncurry,bind_ok,bind_tc_eq])
    | split)

end PTOP.R2L
end
