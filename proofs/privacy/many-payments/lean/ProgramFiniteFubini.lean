import ProgramFiniteBind

noncomputable section
namespace ManySpend.FiniteLaw
open HonestCall
set_option autoImplicit false

theorem listExpect_add {T : Type} (xs : List (T × ℚ)) (f g : T → ℚ) :
    listExpect xs (fun t => f t + g t) = listExpect xs f + listExpect xs g := by
  induction xs with
  | nil => simp [listExpect]
  | cons z xs ih =>
    simp only [listExpect,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem listExpect_mul {T : Type} (xs : List (T × ℚ)) (a : ℚ) (f : T → ℚ) :
    listExpect xs (fun t => a * f t) = a * listExpect xs f := by
  induction xs with
  | nil => simp [listExpect]
  | cons z xs ih =>
    simp only [listExpect,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

/-- Fubini for finite weighted lists; repeated support points are retained. -/
theorem listExpect_comm {T Z : Type} (xs : List (T × ℚ)) (ys : List (Z × ℚ))
    (f : T → Z → ℚ) :
    listExpect xs (fun t => listExpect ys (f t)) =
      listExpect ys (fun z => listExpect xs (fun t => f t z)) := by
  induction xs with
  | nil => simp [listExpect]
  | cons x xs ih =>
    change x.2 * listExpect ys (f x.1) + listExpect xs (fun t => listExpect ys (f t)) =
      listExpect ys (fun z => x.2 * f x.1 z + listExpect xs (fun t => f t z))
    rw [listExpect_add,listExpect_mul,ih]

theorem expectation_comm {T Z : Type} (L : Law T) (M : Law Z) (f : T → Z → ℚ) :
    expectation L (fun t => expectation M (f t)) =
      expectation M (fun z => expectation L (fun t => f t z)) :=
  listExpect_comm L.weights M.weights f

end ManySpend.FiniteLaw
end
#print axioms ManySpend.FiniteLaw.expectation_comm
