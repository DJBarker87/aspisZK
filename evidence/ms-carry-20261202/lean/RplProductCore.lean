import Mathlib.Algebra.BigOperators.Field

/-! Pure product-expectation cores. No protocol imports or assumptions. -/
namespace ManySpend.RplProduct
set_option autoImplicit false

/-- Redrawing a coordinate which the event does not read preserves its mass.
The functionals may be expectations of any normalized finite laws. -/
theorem unused_redraw {A B C : Type}
    (ea : (A → ℚ) → ℚ) (eb : (B → ℚ) → ℚ) (ec : (C → ℚ) → ℚ)
    (hb : ∀ q, eb (fun _ => q) = q) (hc : ∀ q, ec (fun _ => q) = q)
    (f : A → ℚ) :
    ea (fun a => eb (fun _ => f a)) = ea (fun a => ec (fun _ => f a)) := by
  simp only [hb, hc]

/-- Resampling an independent coordinate preserves every joint test of the
retained coordinate and the fresh one. No conditioning or support deletion. -/
theorem independent_resample {A B : Type}
    (ea : (A → ℚ) → ℚ) (eb : (B → ℚ) → ℚ)
    (hb : ∀ q, eb (fun _ => q) = q) (f : A → B → ℚ) :
    ea (fun a => eb (f a)) =
      ea (fun a => eb (fun _ => eb (fun fresh => f a fresh))) := by
  simp only [hb]

/-- Redraw two independent coordinates while keeping all other coordinates.
Fubini is required only between the retained part and the first redraw. -/
theorem joint_resample {A B C : Type}
    (ea : (A → ℚ) → ℚ) (eb : (B → ℚ) → ℚ) (ec : (C → ℚ) → ℚ)
    (ha : ∀ q, ea (fun _ => q) = q) (hc : ∀ q, ec (fun _ => q) = q)
    (comm : ∀ f : A → B → ℚ,
      ea (fun a => eb (f a)) = eb (fun b => ea (fun a => f a b)))
    (f : A → B → C → ℚ) :
    ea (fun a => eb (fun b => ec (f a b))) =
      ea (fun _ => eb (fun b => ec (fun _ => ea (fun a => ec (f a b))))) := by
  simp only [hc, ha]
  exact comm (fun a b => ec (f a b))

/-- An independent choice between two identical marginals has that marginal. -/
theorem select_marginal {A : Type} (ea : (A → ℚ) → ℚ)
    (ha : ∀ q, ea (fun _ => q) = q) (choose : Bool) (f : A → ℚ) :
    ea (fun a => ea (fun b => f (if choose then a else b))) = ea f := by
  cases choose <;> simp only [Bool.false_eq_true, if_false, if_true, ha]

end ManySpend.RplProduct
#print axioms ManySpend.RplProduct.unused_redraw
#print axioms ManySpend.RplProduct.independent_resample
#print axioms ManySpend.RplProduct.joint_resample
