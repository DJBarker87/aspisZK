import GuardBase

namespace PVGuard
open Aeneas Aeneas.Std Result ControlFlow

/-- Invert an ordinary native bind return, without assuming either callee
returns on other inputs or treating a native failure/divergence as an exit. -/
theorem bind_return {A B : Type} (r : Result A) (f : A → Result B) (b : B)
    (h : (do let a ← r; f a) = ok b) : ∃ a, r = ok a ∧ f a = ok b := by
  cases r with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- Generic invariant for returning emitted loops. No native-return totality
premise on callbacks is needed. Strict progress is required only at actual
continuing body returns. -/
theorem loop_returning {S O : Type} (body : S → Result (ControlFlow S O))
    (Inv : S → Prop) (measure : S → Nat) (Post : O → Prop)
    (step : ∀ s, Inv s → ∀ cf, body s = ok cf → match cf with
      | .cont t => Inv t ∧ measure t < measure s
      | .done out => Post out) :
    ∀ s, Inv s → ∀ out, loop body s = ok out → Post out := by
  intro s
  induction hn : measure s using Nat.strong_induction_on generalizing s with
  | h n ih =>
    intro hs out returned
    rw [loop] at returned
    obtain ⟨cf,hcf,htail⟩ := bind_return (body s) _ out returned
    cases cf with
    | done value =>
      change ok value = ok out at htail
      have he := Result.ok_injective htail
      subst out
      exact step s hs (.done value) hcf
    | cont t =>
      obtain ⟨hti,htm⟩ := step s hs (.cont t) hcf
      change loop body t = ok out at htail
      exact ih (measure t) (by omega) t rfl hti out htail

theorem next_val_small (PlatformWord64 : Word64) (i : Usize) (hi : i.val < 1024) :
    (Usize.wrapping_add i 1#usize).val = i.val+1 := by
  rw [Usize.wrapping_add_val_eq]
  have hs : UScalar.size .Usize = 2^64 := by
    simp [UScalar.size_def,UScalarTy.numBits,PlatformWord64]
  rw [hs]
  have hone : (1#usize).val = 1 := by scalar_tac
  rw [hone,Nat.mod_eq_of_lt (by omega)]

#print axioms bind_return
#print axioms loop_returning
#print axioms next_val_small
end PVGuard
