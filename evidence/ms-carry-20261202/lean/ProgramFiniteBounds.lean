import ProgramFiniteFubini
noncomputable section
namespace ManySpend.FiniteLaw
open HonestCall
set_option autoImplicit false

theorem expectation_mono {T : Type} (L : Law T) (f g : T → ℚ)
    (h : ∀ t, f t ≤ g t) : expectation L f ≤ expectation L g := by
  have core : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) → listExpect xs f ≤ listExpect xs g := by
    intro xs
    induction xs with
    | nil => intro hn; exact le_refl _
    | cons z xs ih =>
      intro hn
      exact add_le_add (mul_le_mul_of_nonneg_left (h z.1) (hn z List.mem_cons_self))
        (ih (fun w hw => hn w (List.mem_cons_of_mem z hw)))
  exact core L.weights L.nonnegative

theorem expectation_le_const {T : Type} (L : Law T) (f : T → ℚ) (q : ℚ)
    (h : ∀ t, f t ≤ q) : expectation L f ≤ q := by
  simpa only [expectation_const] using expectation_mono L f (fun _ => q) h

end ManySpend.FiniteLaw
end
#print axioms ManySpend.FiniteLaw.expectation_mono
#print axioms ManySpend.FiniteLaw.expectation_le_const
