import R2LEffectsLoop

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_entropy PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 400000
attribute [local instance] Classical.propDecidable

def getSecretsDetailed (coins : Coins) (available : Fin 16 → Bool)
    (failure : Fin 16 → getrandom_1.error.Error) :
    Except (Option getrandom_1.error.Error) Secrets × List (Fin 16) :=
  if nonzero coins.1 then entropyDetailed coins.1 coins.2 available failure (List.finRange 16)
  else (.error none, [])

theorem getSecretsDetailed_result (coins : Coins) (available : Fin 16 → Bool)
    (failure : Fin 16 → getrandom_1.error.Error) :
    eraseEntropyError (getSecretsDetailed coins available failure).1 = getSecrets coins available := by
  simp only [getSecretsDetailed, getSecrets]
  split
  · exact entropyDetailed_result _ _ _ _ _
  · rfl

/-- Whole emitted per-nonce sampler, including zero nonce, OS error, repeated-zero
exhaustion, first success, both halves, and exact number of consumed tape draws. -/
theorem sampler_refines (nonce : State) (t : PrivateTape) (available : Fin 16 → Bool)
    (failure : Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy
      (tapeEntropy t available failure) (sourceState nonce) 0 =
    let detailed := getSecretsDetailed (nonce,t) available failure
    ok (encodeEntropy wrap32 detailed.1, detailed.2.length) := by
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
      sampler_loop_refines nonce t available failure wrap32 wrap64 row32 row64 0 (by omega)
  · simp [nonz,getSecretsDetailed,encodeEntropy]

#print axioms getSecretsDetailed_result
#print axioms sampler_refines
end PTOP.R2L
end
