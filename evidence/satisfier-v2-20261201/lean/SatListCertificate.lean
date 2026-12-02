import Mathlib.Data.List.Basic

namespace PTOP.Satisfier.ListCertificate
set_option autoImplicit false
variable {A : Type} {P : A → Prop}

/-- Structural certificate for a finite source registry; no finite-field
arithmetic or large source fold is reduced. -/
theorem nil : ∀ x ∈ ([] : List A), P x := by simp

theorem cons (x : A) (xs : List A) (hx : P x) (hs : ∀ y ∈ xs, P y) :
    ∀ y ∈ x :: xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact hs y hy

theorem append (xs ys : List A) (hx : ∀ x ∈ xs, P x) (hy : ∀ y ∈ ys, P y) :
    ∀ x ∈ xs ++ ys, P x := by
  intro x h
  rcases List.mem_append.mp h with h | h
  · exact hx x h
  · exact hy x h

#print axioms cons
#print axioms append
end PTOP.Satisfier.ListCertificate
