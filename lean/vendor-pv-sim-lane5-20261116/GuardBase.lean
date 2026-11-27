import ProverAspis.Funs

/-! Authored lemmas over the fixed client emission, imported by reference.
No generated declaration is reproduced here. -/
namespace PVGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis

abbrev Word64 := System.Platform.numBits = 64
abbrev F := aspis_core.field.M31
abbrev K := aspis_core.field.QM31
abbrev Row := Array F 5#usize
abbrev Mat := Array Row 4#usize

theorem spec_ok_iff (r : Result α) (P : α → Prop) :
    (r ⦃ P ⦄) ↔ ∃ v, r = ok v ∧ P v := by
  cases r <;> simp

theorem array_index {α : Type} {n : Usize} (a : Array α n)
    (i : Usize) (h : i.val < a.length) :
    Array.index_usize a i = ok a.val[i.val] := by
  obtain ⟨v, hv, he⟩ := (spec_ok_iff _ _).mp (Array.index_usize_spec a i h)
  simpa only [he] using hv

theorem array_update {α : Type} {n : Usize} (a : Array α n)
    (i : Usize) (v : α) (h : i.val < a.length) :
    Array.update a i v = ok (a.set i v) := by
  obtain ⟨v, hv, he⟩ := (spec_ok_iff _ _).mp (Array.update_spec a i v h)
  simpa only [he] using hv

theorem next_val (PlatformWord64 : Word64) (i : Usize)
    (h : i.val < 16) : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have hs : UScalar.size .Usize = 2^64 := by
    simp [UScalar.size_def, UScalarTy.numBits, PlatformWord64]
  rw [hs]
  have h1 : (1#usize).val = 1 := by scalar_tac
  rw [h1, Nat.mod_eq_of_lt (by omega)]

/-- Generic total loop rule. The step must establish a strict natural decrease
on every continuation; a returned value must satisfy the actual postcondition. -/
theorem loop_total {S O : Type} (body : S → Result (ControlFlow S O))
    (Inv : S → Prop) (measure : S → Nat) (Post : O → Prop)
    (step : ∀ s, Inv s → ∃ c, body s = ok c ∧
      match c with
      | .cont t => Inv t ∧ measure t < measure s
      | .done a => Post a) :
    ∀ s, Inv s → ∃ a, loop body s = ok a ∧ Post a := by
  intro s
  have H : ∀ n s, measure s = n → Inv s → ∃ a, loop body s = ok a ∧ Post a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hn hi
      obtain ⟨c, hc, hp⟩ := step s hi
      cases c with
      | done a =>
        refine ⟨a, ?_, hp⟩
        rw [loop, hc, bind_ok]
      | cont t =>
        obtain ⟨a, ha, hpost⟩ := ih (measure t) (by omega) t rfl hp.1
        refine ⟨a, ?_, hpost⟩
        rw [loop, hc, bind_ok]
        exact ha
  exact H (measure s) s rfl

#print axioms spec_ok_iff
#print axioms array_index
#print axioms array_update
#print axioms next_val
#print axioms loop_total
end PVGuard
