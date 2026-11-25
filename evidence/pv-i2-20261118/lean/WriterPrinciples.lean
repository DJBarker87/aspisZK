import I2Target
namespace I2
open Aeneas Aeneas.Std Result ProverAspis

/-- Read-sensitive replacement for I1's canonical-word invariant. The predicate
can record every already written cell and every cell outside the writer region. -/
theorem writer_read_invariant {n : Usize}
    (body : Array U32 n × Usize → Result (ControlFlow (Array U32 n × Usize) (Array U32 n)))
    (Inv : Array U32 n × Usize → Prop) (Post : Array U32 n → Prop)
    (step : ∀ a i r, Inv (a, i) → body (a, i) = ok r →
      match r with
      | .cont p => Inv p
      | .done b => Post b)
    (a : Array U32 n) (i : Usize) (out : Array U32 n)
    (ha : Inv (a, i)) (h : loop body (a, i) = ok out) : Post out := by
  exact I1.loop_return_invariant body Inv Post
    (by
      rintro ⟨a, i⟩ ha r hr
      cases r <;> exact step a i _ ha hr) (a, i) ha out h

/-- A successful emitted update has the native array-set read semantics. -/
theorem update_return_eq_set {α : Type} {n : Usize}
    (a b : Array α n) (i : Usize) (x : α)
    (h : Array.update a i x = ok b) : b = a.set i x := by
  unfold Array.update at h
  split at h
  · simp at h
  · exact (Result.ok_injective h).symm

/-- Every cell outside the write address is unchanged. -/
theorem update_read_frame {α : Type} [Inhabited α] {n : Usize}
    (a b : Array α n) (i : Usize) (x : α) (j : Nat)
    (hne : i.val ≠ j) (h : Array.update a i x = ok b) : b[j]! = a[j]! := by
  rw [update_return_eq_set a b i x h]
  exact Array.getElem!_Nat_set_ne a i j x hne

/-- At the write address the value is exactly the supplied word. -/
theorem update_read_written {α : Type} [Inhabited α] {n : Usize}
    (a b : Array α n) (i : Usize) (x : α)
    (hi : i.val < a.length) (h : Array.update a i x = ok b) : b[i.val]! = x := by
  rw [update_return_eq_set a b i x h]
  exact Array.getElem!_Nat_set_eq a i i.val x ⟨rfl, hi⟩

#print axioms update_read_frame
#print axioms update_read_written
#print axioms writer_read_invariant
end I2
