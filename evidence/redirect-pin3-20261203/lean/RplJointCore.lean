import Mathlib.Algebra.BigOperators.Field

/-! Resample an oracle block and one independent tape coordinate together. -/
namespace ManySpend.RplProduct
set_option autoImplicit false

theorem joint_selected_resample {A B C U : Type}
    (ea : (A → ℚ) → ℚ) (eb : (B → ℚ) → ℚ)
    (ec : (C → ℚ) → ℚ) (eu : (U → ℚ) → ℚ) (replace : C → U → C)
    (ha : ∀ q, ea (fun _ => q) = q)
    (hab : ∀ f : A → B → ℚ,
      ea (fun a => eb (f a)) = eb (fun b => ea (fun a => f a b)))
    (hca : ∀ f : C → A → ℚ,
      ec (fun c => ea (f c)) = ea (fun a => ec (fun c => f c a)))
    (resample : ∀ f, ec f = ec (fun c => eu (fun u => f (replace c u))))
    (f : A → B → C → ℚ) :
    ea (fun a => eb (fun b => ec (f a b))) =
      ea (fun _ => eb (fun b => ec (fun c => ea (fun a => eu (fun u => f a b (replace c u)))))) := by
  rw [ha, hab]
  apply congrArg eb
  funext b
  rw [hca]
  apply congrArg ea
  funext a
  exact resample (f a b)

end ManySpend.RplProduct
#print axioms ManySpend.RplProduct.joint_selected_resample
