import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace PTOP.Satisfier.Sparse
set_option autoImplicit false
variable {A M : Type} [AddCommMonoid M]

/-- Sparse source projection checker: only the endpoint-key test is evaluated. -/
theorem filter_no (p : A → Bool) (x : A) (xs ys : List A)
    (hx : p x = false) (hs : xs.filter p = ys) : (x::xs).filter p = ys := by
  simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, hs]

theorem filter_yes (p : A → Bool) (x : A) (xs ys : List A)
    (hx : p x = true) (hs : xs.filter p = ys) : (x::xs).filter p = x::ys := by
  simp only [List.filter_cons, hx, ↓reduceIte, hs]

theorem filter_nil (p : A → Bool) : ([] : List A).filter p = [] := rfl

/-- Unselected values disappear symbolically before any field addition. -/
theorem sum_filter (p : A → Bool) (f : A → M) (xs : List A) :
    (xs.map (fun x => if p x then f x else 0)).sum = ((xs.filter p).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter_cons, h, ih]

#print axioms filter_no
#print axioms sum_filter
end PTOP.Satisfier.Sparse
