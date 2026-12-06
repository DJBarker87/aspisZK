import ProverAspis.Funs

/- Authored source lemmas. Emission is imported by reference, never reproduced.
The array and loop rules follow lane5/GuardBase's generic interface. -/
namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
abbrev PlatformWord64 := System.Platform.numBits = 64
abbrev F := aspis_core.field.M31
abbrev K := aspis_core.field.QM31
abbrev Column := Array F 112#usize
abbrev Matrix := Array (Array F 258#usize) 112#usize
abbrev Raw := Array Column 1024#usize

theorem array_index {α : Type} {n : Usize} (a : Array α n)
    (i : Usize) (h : i.val < a.length) :
    Array.index_usize a i = ok a.val[i.val] := by
  have hs : ∀ (r : Result α) (P : α → Prop),
      (r ⦃ P ⦄) ↔ ∃ v, r = ok v ∧ P v := by intro r P; cases r <;> simp
  obtain ⟨v, hv, he⟩ := (hs _ _).mp (Array.index_usize_spec a i h)
  simpa only [he] using hv

theorem array_update {α : Type} {n : Usize} (a : Array α n)
    (i : Usize) (v : α) (h : i.val < a.length) :
    Array.update a i v = ok (a.set i v) := by
  have hs : ∀ (r : Result (Array α n)) (P : Array α n → Prop),
      (r ⦃ P ⦄) ↔ ∃ v, r = ok v ∧ P v := by intro r P; cases r <;> simp
  obtain ⟨v, hv, he⟩ := (hs _ _).mp (Array.update_spec a i v h)
  simpa only [he] using hv

theorem add_val (word64 : PlatformWord64) (i d : Usize)
    (h : i.val + d.val < 2^64) :
    (Usize.wrapping_add i d).val = i.val + d.val := by
  rw [Usize.wrapping_add_val_eq]
  have hs : UScalar.size .Usize = 2^64 := by
    simp [UScalar.size_def, UScalarTy.numBits, word64]
  rw [hs, Nat.mod_eq_of_lt h]

/-- The step supplies the invariant, exit law and strict decrease. -/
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

#print axioms array_index
#print axioms array_update
#print axioms add_val
#print axioms loop_total
end PVSim.SourceGuard
