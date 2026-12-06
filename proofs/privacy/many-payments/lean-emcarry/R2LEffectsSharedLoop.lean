import R2LEffectsSharedTape

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_entropy PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 600000
attribute [local instance] Classical.propDecidable

/-- The complete emitted sampler loop with shared entropy state. In particular,
the state does not reset between calls: only an accepted pair advances attempt. -/
theorem shared_sampler_loop_refines (nonce : State) (tapes : Fin 8 → PrivateTape)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (k : Fin 8) (j n : Nat) (hj : j ≤ 16) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop
      (sharedEntropy tapes available failure) (drawRange j hj) (sourceState nonce) ⟨k.val,j,n⟩ =
    let detailed := entropyDetailed nonce (tapes k) (available k) (failure k) ((List.finRange 16).drop j)
    ok (encodeEntropy wrap32 detailed.1, sharedFinish ⟨k.val,j,n⟩ detailed.1 detailed.2.length) := by
  suffices ∀ fuel j n (hj : j ≤ 16), j + fuel = 16 →
      StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop
        (sharedEntropy tapes available failure) (drawRange j hj) (sourceState nonce) ⟨k.val,j,n⟩ =
      let detailed := entropyDetailed nonce (tapes k) (available k) (failure k) ((List.finRange 16).drop j)
      ok (encodeEntropy wrap32 detailed.1, sharedFinish ⟨k.val,j,n⟩ detailed.1 detailed.2.length) by
    exact this (16-j) j n hj (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro j n hj hsum
    have he : j = 16 := by omega
    subst j
    rw [sampler_loop_unroll, sampler_body_exhausted _ _ _ _ _ drawRange_end]
    simp [bind_tc_eq, bind_ok, entropyDetailed, encodeEntropy, sharedFinish]
  | succ fuel ih =>
    intro j n hj hsum
    have hjlt : j < 16 := by omega
    let i : Fin 16 := ⟨j,hjlt⟩
    have size : ((Array.to_slice_mut (Array.repeat 64#usize 0#u8)).1).val.length = 64 := by
      simp [Array.to_slice_mut, Array.to_slice]
    rw [sampler_loop_unroll, drawList_cons j hjlt]
    by_cases ready : available k i = true
    · have fill := shared_fill_success tapes available failure k i n _ size ready
      rw [sampler_body_filled _ _ _ _ _ _ _ _ _ wrap32 wrap64 row32 row64 (drawRange_next j hjlt) fill]
      by_cases good : nonzero (tapes k i).1 ∧ nonzero (tapes k i).2
      · simp [good, entropyDetailed, ready, encodeEntropy, i, bind_tc_eq, bind_ok, sharedNext, sharedFinish]
      · simp only [good, ite_false, sharedNext, bind_tc_eq, bind_ok]
        rw [ih (j+1) (n+1) (by omega) (by omega)]
        dsimp only [i] at ready good
        simp only [entropyDetailed, ready, Bool.not_true, Bool.false_eq_true, ite_false, good,
          List.length_cons]
        congr 1
        exact congrArg (fun s => (encodeEntropy wrap32
          (entropyDetailed nonce (tapes k) (available k) (failure k) ((List.finRange 16).drop (j+1))).1, s))
          (shared_finish_rejected ⟨k.val,j,n⟩ _ _)
    · have failed : available k i = false := Bool.eq_false_iff.mpr ready
      have fill := shared_fill_error tapes available failure k i n _ size failed
      rw [sampler_body_os_error _ _ _ _ _ _ _ _ _ wrap64 row64 (drawRange_next j hjlt) fill]
      simp [entropyDetailed, failed, encodeEntropy, i, bind_tc_eq, bind_ok, sharedFinish]

#print axioms shared_sampler_loop_refines
end PTOP.R2L
end
