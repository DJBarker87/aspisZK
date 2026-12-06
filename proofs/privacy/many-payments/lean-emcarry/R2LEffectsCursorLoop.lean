import R2LEffectsSharedLoop

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_entropy PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 600000
attribute [local instance] Classical.propDecidable

/-- Generic cursor embedding: keep immutable coins in the actual entropy state.
The two fill hypotheses are discharged by the concrete interpretation below. -/
theorem cursor_sampler_loop_refines {T : Type} (inst : EntropySource T)
    (embed : SharedCursor → T) (nonce : State) (tapes : Fin 8 → PrivateTape)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (k : Fin 8)
    (fill_ok : ∀ (i : Fin 16) (n : Nat), available k i = true →
      inst.fill (embed ⟨k.val,i.val,n⟩) (Array.to_slice_mut (Array.repeat 64#usize 0#u8)).1 =
        ok (.Ok (), embed (sharedNext ⟨k.val,i.val,n⟩ (nonzero (tapes k i).1 ∧ nonzero (tapes k i).2)),
          (sourcePair (tapes k i).1 (tapes k i).2).to_slice))
    (fill_err : ∀ (i : Fin 16) (n : Nat), available k i = false →
      inst.fill (embed ⟨k.val,i.val,n⟩) (Array.to_slice_mut (Array.repeat 64#usize 0#u8)).1 =
        ok (.Err (failure k i), embed ⟨k.val,i.val+1,n+1⟩,
          (Array.to_slice_mut (Array.repeat 64#usize 0#u8)).1))
    (j n : Nat) (hj : j ≤ 16) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop
      inst (drawRange j hj) (sourceState nonce) (embed ⟨k.val,j,n⟩) =
    let detailed := entropyDetailed nonce (tapes k) (available k) (failure k) ((List.finRange 16).drop j)
    ok (encodeEntropy wrap32 detailed.1, embed (sharedFinish ⟨k.val,j,n⟩ detailed.1 detailed.2.length)) := by
  suffices ∀ fuel j n (hj : j ≤ 16), j + fuel = 16 →
      StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop
        inst (drawRange j hj) (sourceState nonce) (embed ⟨k.val,j,n⟩) =
      let detailed := entropyDetailed nonce (tapes k) (available k) (failure k) ((List.finRange 16).drop j)
      ok (encodeEntropy wrap32 detailed.1, embed (sharedFinish ⟨k.val,j,n⟩ detailed.1 detailed.2.length)) by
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
    rw [sampler_loop_unroll, drawList_cons j hjlt]
    by_cases ready : available k i = true
    · have fill := fill_ok i n ready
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
          (entropyDetailed nonce (tapes k) (available k) (failure k) ((List.finRange 16).drop (j+1))).1, embed s))
          (shared_finish_rejected ⟨k.val,j,n⟩ _ _)
    · have failed : available k i = false := Bool.eq_false_iff.mpr ready
      have fill := fill_err i n failed
      rw [sampler_body_os_error _ _ _ _ _ _ _ _ _ wrap64 row64 (drawRange_next j hjlt) fill]
      simp [entropyDetailed, failed, encodeEntropy, i, bind_tc_eq, bind_ok, sharedFinish]

#print axioms cursor_sampler_loop_refines
end PTOP.R2L
end
