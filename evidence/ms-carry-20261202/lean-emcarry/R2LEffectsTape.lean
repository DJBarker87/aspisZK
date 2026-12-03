import R2LEffectsTapeShape

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_entropy PVSim.Prelude
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

/-- Per-attempt explicit interpretation. The state is the number of fill calls.
Both halves of one draw are consumed together, including failed/zero draws.
The source loop itself enforces the sixteen-draw bound. An out-of-range caller
or wrong buffer size is an interpretation error, retained as outer panic. -/
def tapeEntropy (t : PrivateTape) (available : Fin 16 → Bool)
    (failure : Fin 16 → getrandom_1.error.Error) : EntropySource Nat where
  fill cursor buffer :=
    if h : cursor < 16 then
      if buffer.val.length = 64 then
        let i : Fin 16 := ⟨cursor,h⟩
        if available i then
          ok (.Ok (), cursor + 1, (sourcePair (t i).1 (t i).2).to_slice)
        else ok (.Err (failure i), cursor + 1, buffer)
      else fail .panic
    else fail .panic

theorem tape_fill_success (t : PrivateTape) (available : Fin 16 → Bool)
    (failure : Fin 16 → getrandom_1.error.Error) (i : Fin 16)
    (buffer : Slice U8) (size : buffer.val.length = 64) (ready : available i = true) :
    (tapeEntropy t available failure).fill i.val buffer =
      ok (.Ok (), i.val + 1, (sourcePair (t i).1 (t i).2).to_slice) := by
  simp only [tapeEntropy, dite_eq_left i.isLt, ite_eq_left size, ready, ite_true]

theorem tape_fill_error (t : PrivateTape) (available : Fin 16 → Bool)
    (failure : Fin 16 → getrandom_1.error.Error) (i : Fin 16)
    (buffer : Slice U8) (size : buffer.val.length = 64) (failed : available i = false) :
    (tapeEntropy t available failure).fill i.val buffer =
      ok (.Err (failure i), i.val + 1, buffer) := by
  simp only [tapeEntropy, dite_eq_left i.isLt, ite_eq_left size, failed, Bool.false_eq_true, ite_false]

/-- Strengthening of the privacy model's sampler with its exact consumed indices.
This is a model helper; its projection theorem does not assert source refinement. -/
def entropyWithReads (nonce : State) (t : PrivateTape) (available : Fin 16 → Bool) :
    List (Fin 16) → Except Bool Secrets × List (Fin 16)
  | [] => (.error false, [])
  | i :: is => if !available i then (.error true, [i]) else
      if nonzero (t i).1 ∧ nonzero (t i).2 then
        (.ok ⟨nonce,(t i).1,(t i).2⟩, [i]) else
        let next := entropyWithReads nonce t available is
        (next.1, i :: next.2)

theorem entropyWithReads_result (nonce : State) (t : PrivateTape)
    (available : Fin 16 → Bool) (is : List (Fin 16)) :
    (entropyWithReads nonce t available is).1 = entropy nonce t available is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [entropyWithReads, entropy]
    split
    · rfl
    · split
      · rfl
      · exact ih

/-- Every trace is a prefix; no successful/error branch consumes a suffix. -/
theorem entropyWithReads_prefix (nonce : State) (t : PrivateTape)
    (available : Fin 16 → Bool) (is : List (Fin 16)) :
    ∃ rest, (entropyWithReads nonce t available is).2 ++ rest = is := by
  induction is with
  | nil => exact ⟨[],rfl⟩
  | cons i is ih =>
    simp only [entropyWithReads]
    split
    · exact ⟨is,rfl⟩
    · split
      · exact ⟨is,rfl⟩
      · obtain ⟨rest,hrest⟩ := ih
        exact ⟨rest,congrArg (List.cons i) hrest⟩

def getSecretsWithReads (c : Coins) (available : Fin 16 → Bool) :
    Except Bool Secrets × List (Fin 16) :=
  if nonzero c.1 then entropyWithReads c.1 c.2 available (List.finRange 16)
  else (.error false, [])

theorem getSecretsWithReads_result (c : Coins) (available : Fin 16 → Bool) :
    (getSecretsWithReads c available).1 = getSecrets c available := by
  simp only [getSecretsWithReads, getSecrets]
  split
  · exact entropyWithReads_result _ _ _ _
  · rfl

#print axioms tape_fill_success
#print axioms tape_fill_error
#print axioms entropyWithReads_result
#print axioms entropyWithReads_prefix
#print axioms getSecretsWithReads_result
end PTOP.R2L
end
