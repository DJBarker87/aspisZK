import V1CallExpectation

noncomputable section
open Classical
namespace V1Close
set_option autoImplicit false

/-- Only indices below the actual attempt limit need an expectation law.
This matches the installed eight-attempt environment theorem exactly. -/
theorem callExpectation_map_bounded {O P : Type} (f : O → P)
    (attempt : Nat → (O → ℚ) → ℚ) (attempt' : Nat → (P → ℚ) → ℚ)
    (retry : O → Prop) (retry' : P → Prop) (limit : Nat)
    (ha : ∀ k, k < limit → ∀ test, attempt k (test ∘ f) = attempt' k test)
    (hr : ∀ o, retry o ↔ retry' (f o)) :
    ∀ (n k : Nat), k+n ≤ limit → ∀ (test : PTOP.CallLawPivot.Publication P n → ℚ),
      callExpectation attempt retry n k (fun z => test (z.map (fun p => (p.1,f p.2)))) =
      callExpectation attempt' retry' n k test := by
  intro n
  induction n with
  | zero => intro k bound test; rfl
  | succ n ih =>
    intro k bound test
    simp only [callExpectation]
    rw [← ha k (by omega)]
    congr 1
    funext o
    simp only [Function.comp_apply,Option.map_some]
    by_cases h : retry o
    · simp only [h,(hr o).mp h,ite_true]
      rw [← ih (k+1) (by omega)]
      congr 1
      funext z
      cases z <;> rfl
    · simp only [h,not_iff_not.mpr (hr o) |>.mp h,ite_false]

#print axioms callExpectation_map_bounded
end V1Close
