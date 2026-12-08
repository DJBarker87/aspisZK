import R2LEffectsHistory
import R2LEffectsLoopStep
import R2LEffectsRange
import R2LEffectsWrappers

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Success preserves the caller nonce; continuing preserves the next range.
Opaque wrappers and arbitrary entropy are left uninterpreted. -/
theorem sampler_body_nonce {T : Type} (inst : EntropySource T)
    (nonce : Array U8 32#usize) (iter next : core.ops.range.Range Usize)
    (state : T) (i : Usize)
    (step : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some i,next)) :
    EffectReturns (fun out => match out with
      | .cont pair => pair.1 = next
      | .done (.Ok secret, _) => secret.mask_nonce = nonce
      | .done (.Err _, _) => True)
      (StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body inst nonce iter state) := by
  unfold StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body
  simp only [step,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
  apply effect_returns_bind_all
  intro bytes
  apply effect_returns_bind_all
  rintro ⟨slice,back⟩
  apply effect_returns_bind_all
  rintro ⟨out,entropy,slice'⟩
  cases out <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    StateOnlyAttemptEntropyError.Insts.CoreConvertFromError,
    StateOnlyAttemptEntropyError.Insts.CoreConvertFromError.from,bind_tc_eq,bind_ok]
  all_goals repeat' (first
    | (with_reducible apply effect_returns_ok; first | rfl | trivial)
    | (with_reducible apply effect_returns_bind_all; intro x)
    | (simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry])
    | split)

/-- Every successful return of the bounded native sampler loop retains nonce.
This is independent of entropy availability and zeroizing behavior. -/
theorem sampler_loop_nonce {T : Type} (inst : EntropySource T)
    (nonce : Array U8 32#usize) (j : Nat) (hj : j ≤ 16) (state : T) :
    EffectReturns (fun out => ∀ secret, out.1 = .Ok secret → secret.mask_nonce = nonce)
      (StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop inst (drawRange j hj) nonce state) := by
  suffices ∀ fuel j (hj : j ≤ 16), j + fuel = 16 → ∀ state,
      EffectReturns (fun out => ∀ secret, out.1 = .Ok secret → secret.mask_nonce = nonce)
        (StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop inst (drawRange j hj) nonce state) by
    exact this (16-j) j hj (by omega) state
  intro fuel
  induction fuel with
  | zero =>
      intro j hj count state
      have eq : j = 16 := by omega
      subst j
      rw [sampler_loop_unroll,sampler_body_exhausted _ _ _ _ _ drawRange_end]
      simp only [bind_tc_eq,bind_ok]
      exact effect_returns_ok _ _ (by intro secret h; cases h)
  | succ fuel ih =>
      intro j hj count state
      have bound : j < 16 := by omega
      rw [sampler_loop_unroll]
      apply effect_returns_bind
      intro out returned
      have shape := sampler_body_nonce inst nonce _ _ state _ (drawRange_next j bound) out returned
      cases out with
      | cont pair =>
          rcases pair with ⟨next,state'⟩
          change next = drawRange (j+1) (by omega) at shape
          subst next
          exact ih (j+1) (by omega) (by omega) state'
      | done pair =>
          rcases pair with ⟨result,state'⟩
          cases result with
          | Err error => exact effect_returns_ok _ _ (by intro secret h; cases h)
          | Ok secret =>
              apply effect_returns_ok
              intro other h
              cases h
              exact shape

/-- The complete per-nonce sampler preserves nonce on success, with no library
row, platform, success, allocation, or entropy-distribution assumption. -/
theorem sampler_success_nonce {T : Type} (inst : EntropySource T)
    (nonce : Array U8 32#usize) (state : T) :
    EffectReturns (fun out => ∀ secret, out.1 = .Ok secret → secret.mask_nonce = nonce)
      (StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy inst nonce state) := by
  have zeroIndex : drawIndex 0 (by omega) = 0#usize := by
    apply UScalar.eq_of_val_eq
    exact drawIndex_val _ _
  have range0 : ({start := 0#usize, «end» := ENTROPY_RETRY_LIMIT} : core.ops.range.Range Usize) =
      drawRange 0 (by omega) := by simp [drawRange,zeroIndex,ENTROPY_RETRY_LIMIT]
  unfold StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy
  apply effect_returns_bind_all
  intro guard
  cases guard <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true]
  · rw [range0]
    exact sampler_loop_nonce inst nonce 0 (by omega) state
  · exact effect_returns_ok _ _ (by intro secret h; cases h)

end PTOP.R2L
end
