import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Generic finite hybrid arithmetic. No cryptographic or acceptance premise. -/
set_option autoImplicit false
namespace AspisRR

/-- Unweighted additive envelope inside the product of per-call ratios. -/
theorem ratio_additive_compose (p a e : Nat → ℚ) (n : Nat)
    (ha : ∀ j < n, 1 ≤ a j) (he : ∀ j < n, 0 ≤ e j)
    (step : ∀ j < n, p j ≤ a j * (p (j+1) + e j)) :
    p 0 ≤ (∏ j ∈ Finset.range n, a j) *
      (p n + ∑ j ∈ Finset.range n, e j) := by
  induction n generalizing p a e with
  | zero => simpa using le_refl (p 0)
  | succ n ih =>
    have tail := ih (fun j => p (j+1)) (fun j => a (j+1)) (fun j => e (j+1))
      (fun j hj => ha (j+1) (by omega))
      (fun j hj => he (j+1) (by omega))
      (fun j hj => step (j+1) (by omega))
    have prod_ge : ∀ m ≤ n, 1 ≤ ∏ j ∈ Finset.range m, a (j+1) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ]
        have hp := ihm (by omega)
        have hlast := ha (m+1) (by omega)
        nlinarith
    have prod_ge := prod_ge n (le_refl n)
    have h0 := step 0 (by omega)
    have extra : e 0 ≤ (∏ j ∈ Finset.range n, a (j+1)) * e 0 := by
      nlinarith [he 0 (by omega)]
    have a0 : 0 ≤ a 0 := le_trans (by norm_num) (ha 0 (by omega))
    calc
      p 0 ≤ a 0 * (p 1 + e 0) := h0
      _ ≤ a 0 * ((∏ j ∈ Finset.range n, a (j+1)) *
          (p (n+1) + ∑ j ∈ Finset.range n, e (j+1)) +
          (∏ j ∈ Finset.range n, a (j+1)) * e 0) :=
        mul_le_mul_of_nonneg_left (add_le_add tail extra) a0
      _ = _ := by
        rw [Finset.prod_range_succ', Finset.sum_range_succ']
        ring

/-- The pole loss is once per oracle call, including calls returning bottom. -/
def poleFactor (δ : ℚ) : ℚ := (1-δ)⁻¹

/-- Candidate ratio route. Its per-call domination is a premise, not a result. -/
theorem pole_compose (p e : Nat → ℚ) (δ : ℚ) (n : Nat)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (he : ∀ j < n, 0 ≤ e j)
    (step : ∀ j < n, p j ≤ poleFactor δ * (p (j+1) + e j)) :
    p 0 ≤ poleFactor δ ^ n * (p n + ∑ j ∈ Finset.range n, e j) := by
  have hf : 1 ≤ poleFactor δ := by
    unfold poleFactor
    have hp : 0 < 1-δ := by linarith
    have hi : 0 < (1-δ)⁻¹ := inv_pos.mpr hp
    have hid : (1-δ) * (1-δ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hp)
    nlinarith
  simpa using ratio_additive_compose p (fun _ => poleFactor δ) e n
    (fun _ _ => hf) he step

#print axioms ratio_additive_compose
#print axioms pole_compose
end AspisRR
