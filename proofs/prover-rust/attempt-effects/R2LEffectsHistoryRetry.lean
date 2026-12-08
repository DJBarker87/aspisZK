import R2LEffectsHistoryTimed
import R2LEffectsHistoryProvider

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 700000

/-- Retry history counts reservations against actual returned provider entries.
The provider law is internal and is instantiated by publication_provider_entered. -/
theorem retry_history_counted {F File Err Kind H C P : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (checkInst : prover.AttemptCheck C) (providerInst : prover.AttemptSecretsProvider P)
    (entered : P → Nat)
    (providerLaw : ∀ provider ki, entered provider = ki.val → ki.val < 8 →
      EffectReturns (fun pair => entered pair.2 = ki.val+1) (providerInst.attempt_secrets provider ki))
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation) (variant : transport.Variant) (hash : H)
    (platform : I1.PlatformWord64) (fuel : Nat) :
    ∀ (ki : Usize) (initial : LedgerModelState F Err Kind) (provider : P) (check : C),
    ki.val + fuel = 8 → entered provider = ki.val →
    EffectReturns (fun out => ki.val ≤ entered out.2.2.1 ∧ entered out.2.2.1 ≤ 8 ∧
      LedgerProgress fs initial out.2.1 (entered out.2.2.1 - ki.val))
      (prover.retry_attempt digest providerInst (ledgerModelStore fs) checkInst
        pub compiled variant hash initial provider ki check) := by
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
      exact ⟨by try dsimp only; omega,by try dsimp only; omega,ledger_progress_refl fs initial _⟩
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
      have nextEntered := providerLaw provider ki order bound (result,next) returned
      change entered next = ki.val + 1 at nextEntered
      cases result with
      | Err error =>
          simp only [Aeneas.Std.uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,
            bind_tc_eq]
          apply effect_returns_ok
          exact ⟨by try dsimp only; omega,by try dsimp only; omega,ledger_progress_refl fs initial _⟩
      | Ok secret =>
          simp only [Aeneas.Std.uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
          apply effect_returns_bind
          rintro ⟨out,final,check'⟩ attemptReturned
          have progress := timed_history_progress fs digest checkInst pub compiled variant secret hash
            initial check (out,final,check') attemptReturned
          have finish : ki.val ≤ entered next ∧ entered next ≤ 8 ∧
              LedgerProgress fs initial final (entered next-ki.val) := by
            refine ⟨by omega,by omega,?_⟩
            exact ledger_progress_mono fs initial final progress (by omega)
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
              obtain ⟨lower,upper,run⟩ := suffix value hv
              refine ⟨by omega,upper,?_⟩
              have whole := ledger_progress_trans fs initial final value.2.1 progress run
              exact ledger_progress_mono fs initial value.2.1 whole (by omega)

/-- Generic entry guard is retained, so unsupported variants return no history. -/
theorem core_history_counted {F File Err Kind H C P : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (checkInst : prover.AttemptCheck C) (providerInst : prover.AttemptSecretsProvider P)
    (entered : P → Nat)
    (providerLaw : ∀ provider ki, entered provider = ki.val → ki.val < 8 →
      EffectReturns (fun pair => entered pair.2 = ki.val+1) (providerInst.attempt_secrets provider ki))
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation) (variant : transport.Variant) (hash : H)
    (platform : I1.PlatformWord64) (initial : LedgerModelState F Err Kind)
    (provider : P) (check : C) (zero : entered provider = 0) :
    EffectReturns (fun out => entered out.2.2.1 ≤ 8 ∧
      LedgerProgress fs initial out.2.1 (entered out.2.2.1))
      (prover.prove_masked_retrying_from_timed_with_digest digest providerInst (ledgerModelStore fs)
        checkInst pub compiled variant hash initial provider check) := by
  unfold prover.prove_masked_retrying_from_timed_with_digest
  apply effect_returns_bind_all
  intro guard
  cases guard <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true]
  · intro value returned
    obtain ⟨_,bound,run⟩ := retry_history_counted fs digest checkInst providerInst entered providerLaw
      pub compiled variant hash platform 8 0#usize initial provider check rfl zero value returned
    change LedgerProgress fs initial value.2.1 (entered value.2.2.1 - 0) at run
    exact ⟨bound,by simpa only [Nat.sub_zero] using run⟩
  · exact effect_returns_ok _ _ ⟨by try dsimp only; omega,ledger_progress_refl fs initial _⟩

end PTOP.R2L
end
