import R2LEffectsIndexedHistory
import R2LEffectsHistoryRetry

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy RealR1_client.publication
set_option autoImplicit false
set_option maxHeartbeats 700000

/-- Full native retries preserve keys and bind every reservation to its actual
provider index and source public-digest occurrence, including all error paths. -/
theorem retry_indexed_history {F File Err Kind H C Ent : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (checkInst : prover.AttemptCheck C) (entropySource : EntropySource Ent)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation) (variant : transport.Variant) (hash : H)
    (platform : I1.PlatformWord64) (fuel : Nat) :
    ∀ (ki : Usize) (initial : LedgerModelState F Err Kind)
      (provider : PublicationSecrets Ent) (check : C),
    ki.val + fuel = 8 → provider.entered.val = ki.val →
    EffectReturns (fun out => out.2.2.1.keys = provider.keys ∧
      IndexedLedgerRun fs digest pub hash provider.keys ki.val initial out.2.2.1.entered.val out.2.1)
      (prover.retry_attempt digest
        (PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider entropySource)
        (ledgerModelStore fs) checkInst pub compiled variant hash initial provider ki check) := by
  induction fuel with
  | zero =>
      intro ki initial provider check count order
      have cap : ki ≥ prover.ATTEMPT_CAP := by
        rw [show prover.ATTEMPT_CAP = 8#usize from by unfold prover.ATTEMPT_CAP; rfl]
        change ki.val ≥ 8
        omega
      rw [prover.retry_attempt.eq_def]
      simp only [cap,ite_true]
      apply effect_returns_ok
      refine ⟨rfl,?_⟩
      simpa only [order] using IndexedLedgerRun.nil (fs := fs) (digest := digest)
        (pub := pub) (hash := hash) (keys := provider.keys) ki.val initial
  | succ fuel ih =>
      intro ki initial provider check count order
      have bound : ki.val < 8 := by omega
      have cap : ¬ki ≥ prover.ATTEMPT_CAP := by
        rw [show prover.ATTEMPT_CAP = 8#usize from by unfold prover.ATTEMPT_CAP; rfl]
        change ¬ki.val ≥ 8
        omega
      have nextVal : (Usize.wrapping_add ki 1#usize).val = ki.val+1 :=
        I2.wrap_add_small platform ki 1#usize (by change ki.val+1 < 65536; omega)
      have nextCount : (Usize.wrapping_add ki 1#usize).val + fuel = 8 := by omega
      rw [prover.retry_attempt.eq_def]
      simp only [cap,ite_false]
      apply effect_returns_bind
      rintro ⟨result,next⟩ returned
      have nextEntered := publication_provider_entered entropySource platform provider ki order bound (result,next) returned
      change next.entered.val = ki.val+1 at nextEntered
      obtain ⟨keysSame,nonceEq⟩ := publication_provider_nonce entropySource provider ki
        (UScalar.eq_of_val_eq order.symm) (result,next) returned
      change next.keys = provider.keys at keysSame
      cases result with
      | Err error =>
          simp only [Aeneas.Std.uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,
            bind_tc_eq]
          apply effect_returns_ok
          refine ⟨keysSame,?_⟩
          rw [nextEntered]
          exact .cons (Or.inl rfl) (.nil _ _)
      | Ok secret =>
          simp only [Aeneas.Std.uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
          apply effect_returns_bind
          rintro ⟨out,final,check'⟩ attemptReturned
          have step := timed_indexed_step fs digest checkInst pub compiled variant secret hash
            initial check provider.keys ki (nonceEq secret rfl) (out,final,check') attemptReturned
          have finish : next.keys = provider.keys ∧
              IndexedLedgerRun fs digest pub hash provider.keys ki.val initial next.entered.val final := by
            refine ⟨keysSame,?_⟩
            rw [nextEntered]
            exact .cons step (.nil _ _)
          simp only [Aeneas.Std.uncurry]
          cases out with
          | Ok pair =>
              cases pair
              simp only [lift,bind_tc_eq,bind_ok]
              exact effect_returns_ok _ _ finish
          | Err error =>
              cases error <;> simp only [lift,bind_tc_eq,bind_ok]
              all_goals first
                | exact effect_returns_ok _ _ finish
                | skip
              have suffix := ih (Usize.wrapping_add ki 1#usize) final next check' nextCount (by omega)
              intro value hv
              obtain ⟨keyFinal,run⟩ := suffix value hv
              refine ⟨keyFinal.trans keysSame,?_⟩
              rw [keysSame,nextVal] at run
              exact .cons step run

/-- The source entry's variant guard preserves the empty interval on rejection. -/
theorem core_indexed_history {F File Err Kind H C Ent : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (checkInst : prover.AttemptCheck C) (entropySource : EntropySource Ent)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation) (variant : transport.Variant) (hash : H)
    (platform : I1.PlatformWord64) (initial : LedgerModelState F Err Kind)
    (provider : PublicationSecrets Ent) (check : C) (zero : provider.entered.val = 0) :
    EffectReturns (fun out => out.2.2.1.keys = provider.keys ∧
      IndexedLedgerRun fs digest pub hash provider.keys 0 initial out.2.2.1.entered.val out.2.1)
      (prover.prove_masked_retrying_from_timed_with_digest digest
        (PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider entropySource)
        (ledgerModelStore fs) checkInst pub compiled variant hash initial provider check) := by
  unfold prover.prove_masked_retrying_from_timed_with_digest
  apply effect_returns_bind_all
  intro guard
  cases guard <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true]
  · exact retry_indexed_history fs digest checkInst entropySource pub compiled variant hash platform
      8 0#usize initial provider check rfl zero
  · apply effect_returns_ok
    refine ⟨rfl,?_⟩
    rw [zero]
    exact .nil _ _

end PTOP.R2L
end
