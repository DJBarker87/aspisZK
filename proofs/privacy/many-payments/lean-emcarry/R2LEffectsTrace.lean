import R2LEffectsTape

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep PVSim.Prelude
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

/-- Paired sampler specification retains both the exact native OS error payload
and the indices of consumed fills. None means retry exhaustion. -/
def entropyDetailed (nonce : State) (t : PrivateTape) (available : Fin 16 → Bool)
    (failure : Fin 16 → getrandom_1.error.Error) :
    List (Fin 16) → Except (Option getrandom_1.error.Error) Secrets × List (Fin 16)
  | [] => (.error none, [])
  | i :: is => if !available i then (.error (some (failure i)), [i]) else
      if nonzero (t i).1 ∧ nonzero (t i).2 then
        (.ok ⟨nonce,(t i).1,(t i).2⟩, [i]) else
        let next := entropyDetailed nonce t available failure is
        (next.1, i :: next.2)

def eraseEntropyError : Except (Option getrandom_1.error.Error) Secrets → Except Bool Secrets
  | .ok secret => .ok secret
  | .error none => .error false
  | .error (some _) => .error true

/-- Exact projection to the published model's result, preserving its two error classes. -/
theorem entropyDetailed_result (nonce : State) (t : PrivateTape)
    (available : Fin 16 → Bool) (failure : Fin 16 → getrandom_1.error.Error)
    (is : List (Fin 16)) :
    eraseEntropyError (entropyDetailed nonce t available failure is).1 = entropy nonce t available is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [entropyDetailed, entropy]
    split
    · rfl
    · split
      · rfl
      · exact ih

theorem entropyDetailed_reads (nonce : State) (t : PrivateTape)
    (available : Fin 16 → Bool) (failure : Fin 16 → getrandom_1.error.Error)
    (is : List (Fin 16)) :
    (entropyDetailed nonce t available failure is).2 = (entropyWithReads nonce t available is).2 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [entropyDetailed, entropyWithReads]
    split
    · rfl
    · split
      · rfl
      · exact congrArg (List.cons i) ih

theorem entropyDetailed_prefix (nonce : State) (t : PrivateTape)
    (available : Fin 16 → Bool) (failure : Fin 16 → getrandom_1.error.Error)
    (is : List (Fin 16)) :
    ∃ rest, (entropyDetailed nonce t available failure is).2 ++ rest = is := by
  rw [entropyDetailed_reads]
  exact entropyWithReads_prefix nonce t available is

/-- Symbolic suffix decomposition used by the bounded source-loop induction. -/
theorem drawList_cons (j : Nat) (h : j < 16) :
    (List.finRange 16).drop j = ⟨j,h⟩ :: (List.finRange 16).drop (j+1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_finRange]
  rfl

#print axioms entropyDetailed_result
#print axioms entropyDetailed_reads
#print axioms entropyDetailed_prefix
#print axioms drawList_cons
end PTOP.R2L
end
