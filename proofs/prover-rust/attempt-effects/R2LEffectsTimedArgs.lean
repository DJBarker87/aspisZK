import R2LEffectsReservationArgs

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The reservation arguments come from the actual public-byte digest call and
the supplied secret's nonce. This names the source hash occurrence, not an
asserted random-oracle address or an equality with the privacy-model serializer. -/
theorem timed_reservation_arguments {F File Err Kind H C : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (checkInst : prover.AttemptCheck C)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation) (variant : transport.Variant)
    (secret : StateOnlyAttemptSecrets) (hash : H)
    (initial : LedgerModelState F Err Kind) (check : C) :
    EffectReturns (fun out => out.2.1 = initial ∨ ∃ bytes statement reserved,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub = ok (.Ok bytes) ∧
      digest.digest hash (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes])) = ok statement ∧
      LedgerModelStep fs initial statement secret.mask_nonce reserved out.2.1)
      (prover.prove_masked_attempt_timed_with_digest digest (ledgerModelStore fs) checkInst
        pub compiled variant hash secret initial check) := by
  unfold prover.prove_masked_attempt_timed_with_digest
  apply effect_returns_bind
  intro bytesResult publicReturned
  cases bytesResult with
  | Err error =>
      simp only [core.result.Result.map_err,
        prover.prove_masked_attempt_timed_with_digest.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
        prover.prove_masked_attempt_timed_with_digest.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,bind_tc_eq,bind_ok]
      exact effect_returns_ok _ _ (Or.inl rfl)
  | Ok bytes =>
      simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_eq,bind_ok,lift]
      apply effect_returns_bind
      intro statement digestReturned
      simp only [StateOnlyAttemptSecrets.impl.mask_nonce,
        aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
        bind_tc_eq,bind_ok,lift]
      have finish : ∀ binding,
          EffectReturns (fun out => out.2.1 = initial ∨ ∃ bytes statement reserved,
            aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub = ok (.Ok bytes) ∧
            digest.digest hash (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes])) = ok statement ∧
            LedgerModelStep fs initial statement secret.mask_nonce reserved out.2.1)
          (prover.prove_masked_with_attempt digest checkInst (ledgerModelStore fs) pub compiled variant hash
            { statement_digest := statement, mask_nonce := secret.mask_nonce,
              mask_layout_fingerprint := aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1,
              layout_factor_fingerprint := aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 }
            binding secret initial check) := by
        intro binding out returned
        rcases attempt_reservation_at fs digest checkInst pub compiled variant secret hash binding _ initial check out returned with same | ⟨reserved,step⟩
        · exact Or.inl same
        · exact Or.inr ⟨bytes,statement,reserved,publicReturned,digestReturned,step⟩
      repeat' (first
        | (with_reducible exact finish _)
        | (with_reducible apply effect_returns_bind_all; intro x)
        | (simp only [Aeneas.Std.uncurry,bind_ok,bind_tc_eq]))

end PTOP.R2L
end
