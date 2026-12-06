import R2LEffectsCursorSampler

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open aspis_prover.state_only_entropy
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

/-- Immutable coins and mutable cursor in the actual entropy state. Thus the
EntropySource instance is fixed across all coins, as PublicationHarness requires. -/
abbrev CallEntropyState := PC50 × SharedCursor

def callEntropy (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) : EntropySource CallEntropyState where
  fill state buffer := do
    let (result, cursor, out) ←
      (sharedEntropy (fun k => (coinsOf50 state.1 k).2) available failure).fill state.2 buffer
    ok (result, (state.1,cursor), out)

def initialCallEntropy (pc : PC50) : CallEntropyState := (pc,⟨0,0,0⟩)

theorem call_fill_success (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (k : Fin 8) (j : Fin 16) (n : Nat) (buffer : Slice U8)
    (size : buffer.val.length = 64) (ready : available k j = true) :
    (callEntropy available failure).fill (pc,⟨k.val,j.val,n⟩) buffer =
      ok (.Ok (), (pc,sharedNext ⟨k.val,j.val,n⟩
          (nonzero ((coinsOf50 pc k).2 j).1 ∧ nonzero ((coinsOf50 pc k).2 j).2)),
        (sourcePair ((coinsOf50 pc k).2 j).1 ((coinsOf50 pc k).2 j).2).to_slice) := by
  simp only [callEntropy]
  rw [shared_fill_success _ _ _ k j n buffer size ready]
  simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry]

theorem call_fill_error (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (k : Fin 8) (j : Fin 16) (n : Nat) (buffer : Slice U8)
    (size : buffer.val.length = 64) (failed : available k j = false) :
    (callEntropy available failure).fill (pc,⟨k.val,j.val,n⟩) buffer =
      ok (.Err (failure k j), (pc,⟨k.val,j.val+1,n+1⟩),buffer) := by
  simp only [callEntropy]
  rw [shared_fill_error _ _ _ k j n buffer size failed]
  simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry]

/-- Every call, including zero nonce and both error classes, with immutable
PC50 coins and the exact final shared cursor. No fresh entropy reset premise. -/
theorem call_sampler_refines (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (k : Fin 8) (n : Nat) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy
      (callEntropy available failure) (sourceState (coinsOf50 pc k).1) (pc,⟨k.val,0,n⟩) =
    let detailed := getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)
    ok (encodeEntropy wrap32 detailed.1, (pc,sharedFinish ⟨k.val,0,n⟩ detailed.1 detailed.2.length)) := by
  apply cursor_sampler_refines (callEntropy available failure) (fun cursor => (pc,cursor))
    (coinsOf50 pc k).1 (fun a => (coinsOf50 pc a).2) available failure
    wrap32 wrap64 row32 row64 k
  · intro j n ready
    apply call_fill_success pc available failure k j n _ _ ready
    simp [Array.to_slice_mut, Array.to_slice]
  · intro j n failed
    apply call_fill_error pc available failure k j n _ _ failed
    simp [Array.to_slice_mut, Array.to_slice]

#print axioms call_fill_success
#print axioms call_fill_error
#print axioms call_sampler_refines
end PTOP.R2L
end
