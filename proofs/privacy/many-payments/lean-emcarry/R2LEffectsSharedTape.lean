import R2LEffectsSampler

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep PVSim.Prelude
open aspis_prover.state_only_entropy
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

/-- State of one explicit eight-attempt entropy interpretation. The tapes and
availability/error functions are immutable parameters of the interpretation.
Successful pairs advance the attempt, rejected pairs advance only the draw.
The total fill count is retained, including a failing OS call. -/
structure SharedCursor where
  attempt : Nat
  draw : Nat
  fills : Nat
  deriving DecidableEq

def sharedNext (s : SharedCursor) (accepted : Prop) [Decidable accepted] : SharedCursor :=
  if accepted then ⟨s.attempt + 1, 0, s.fills + 1⟩
  else ⟨s.attempt, s.draw + 1, s.fills + 1⟩

def sharedEntropy (tapes : Fin 8 → PrivateTape)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) : EntropySource SharedCursor where
  fill s buffer :=
    if hk : s.attempt < 8 then
      if hj : s.draw < 16 then
        if buffer.val.length = 64 then
          let k : Fin 8 := ⟨s.attempt,hk⟩
          let j : Fin 16 := ⟨s.draw,hj⟩
          if available k j then
            ok (.Ok (), sharedNext s (nonzero (tapes k j).1 ∧ nonzero (tapes k j).2),
              (sourcePair (tapes k j).1 (tapes k j).2).to_slice)
          else ok (.Err (failure k j), sharedNext s False, buffer)
        else fail .panic
      else fail .panic
    else fail .panic

theorem shared_fill_success (tapes : Fin 8 → PrivateTape)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (k : Fin 8) (j : Fin 16) (n : Nat) (buffer : Slice U8)
    (size : buffer.val.length = 64) (ready : available k j = true) :
    (sharedEntropy tapes available failure).fill ⟨k.val,j.val,n⟩ buffer =
      ok (.Ok (), sharedNext ⟨k.val,j.val,n⟩ (nonzero (tapes k j).1 ∧ nonzero (tapes k j).2),
        (sourcePair (tapes k j).1 (tapes k j).2).to_slice) := by
  simp only [sharedEntropy, dite_eq_left k.isLt, dite_eq_left j.isLt,
    ite_eq_left size, ready, ite_true]

theorem shared_fill_error (tapes : Fin 8 → PrivateTape)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (k : Fin 8) (j : Fin 16) (n : Nat) (buffer : Slice U8)
    (size : buffer.val.length = 64) (failed : available k j = false) :
    (sharedEntropy tapes available failure).fill ⟨k.val,j.val,n⟩ buffer =
      ok (.Err (failure k j), ⟨k.val,j.val+1,n+1⟩,buffer) := by
  simp only [sharedEntropy, dite_eq_left k.isLt, dite_eq_left j.isLt,
    ite_eq_left size, failed, Bool.false_eq_true, ite_false, sharedNext]

/-- Terminal state of a sampler call starting at this cursor. An error keeps
the current attempt; no later callback is reached by the source retry loop. -/
def sharedFinish (s : SharedCursor)
    (result : Except (Option getrandom_1.error.Error) Secrets) (reads : Nat) : SharedCursor :=
  match result with
  | .ok _ => ⟨s.attempt+1,0,s.fills+reads⟩
  | .error _ => ⟨s.attempt,s.draw+reads,s.fills+reads⟩

/-- Pure cursor invariant for one rejected pair followed by any suffix. -/
theorem shared_finish_rejected (s : SharedCursor)
    (result : Except (Option getrandom_1.error.Error) Secrets) (reads : Nat) :
    sharedFinish (sharedNext s False) result reads = sharedFinish s result (reads+1) := by
  cases result <;> simp [sharedFinish, sharedNext, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem shared_finish_fills (s : SharedCursor)
    (result : Except (Option getrandom_1.error.Error) Secrets) (reads : Nat) :
    (sharedFinish s result reads).fills = s.fills + reads := by
  cases result <;> rfl

#print axioms shared_fill_success
#print axioms shared_fill_error
#print axioms shared_finish_rejected
#print axioms shared_finish_fills
end PTOP.R2L
end
