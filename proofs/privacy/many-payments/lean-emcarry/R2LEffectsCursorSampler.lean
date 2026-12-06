import R2LEffectsCursorLoop

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_entropy PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 400000
attribute [local instance] Classical.propDecidable

/-- Whole emitted per-nonce sampler, including zero nonce, OS error, repeated-zero
exhaustion, first success, both halves, and exact number of consumed tape draws. -/
theorem cursor_sampler_refines {T : Type} (inst : EntropySource T)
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
    (n : Nat) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy
      inst (sourceState nonce) (embed ⟨k.val,0,n⟩) =
    let detailed := getSecretsDetailed (nonce,tapes k) (available k) (failure k)
    ok (encodeEntropy wrap32 detailed.1, embed (sharedFinish ⟨k.val,0,n⟩ detailed.1 detailed.2.length)) := by
  have zeroIndex : drawIndex 0 (by omega) = 0#usize := by
    apply UScalar.eq_of_val_eq
    exact drawIndex_val _ _
  have range0 : ({start := 0#usize, «end» := ENTROPY_RETRY_LIMIT} : core.ops.range.Range Usize) =
      drawRange 0 (by omega) := by
    simp [drawRange, zeroIndex, ENTROPY_RETRY_LIMIT]
  simp only [StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy, byte_array_eq,
    sourceState_eq_zero_iff]
  by_cases nonz : nonzero nonce
  · simp only [nonz, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    rw [range0]
    simpa [getSecretsDetailed,nonz] using
      cursor_sampler_loop_refines inst embed nonce tapes available failure wrap32 wrap64 row32 row64
        k fill_ok fill_err 0 n (by omega)
  · simp [nonz,getSecretsDetailed,encodeEntropy,sharedFinish]

#print axioms cursor_sampler_refines
end PTOP.R2L
end
