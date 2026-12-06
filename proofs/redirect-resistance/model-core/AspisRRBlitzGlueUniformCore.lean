import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace AspisRR.BlitzGlue
open scoped BigOperators
variable {J B : Type} [Fintype J] [DecidableEq J] [Fintype B] [Nonempty B]
def avg {X : Type} [Fintype X] (f : X → ℚ) : ℚ := (∑ x, f x) / Fintype.card X

def coordSwap (i : J) (z : (J → B) × B) : (J → B) × B := (Function.update z.1 i z.2, z.1 i)

theorem coordSwap_inv (i : J) : Function.Involutive (coordSwap (B := B) i) := by
  intro z
  rcases z with ⟨f,b⟩
  apply Prod.ext
  · funext j
    by_cases h : j = i <;> simp [coordSwap, Function.update, h]
  · simp [coordSwap]

theorem avg_update (i : J) (f : (J → B) → ℚ) :
    avg f = avg (fun v => avg (fun b => f (Function.update v i b))) := by
  classical
  let e : ((J → B) × B) ≃ ((J → B) × B) := { toFun := coordSwap i, invFun := coordSwap i, left_inv := coordSwap_inv i, right_inv := coordSwap_inv i }
  have h : (∑ z : (J → B) × B, f z.1) = ∑ z : (J → B) × B, f (Function.update z.1 i z.2) := by
    exact (Equiv.sum_comp e (fun z => f z.1)).symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hB : (Fintype.card B : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hV : (Fintype.card (J → B) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold avg
  rw [← Finset.sum_div]
  rw [← Finset.mul_sum] at h
  field_simp
  simpa only [mul_comm] using h
end AspisRR.BlitzGlue

#check @AspisRR.BlitzGlue.avg_update
#print axioms AspisRR.BlitzGlue.avg_update
