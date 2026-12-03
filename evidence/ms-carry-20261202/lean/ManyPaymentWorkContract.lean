import ManyPaymentArithmetic

/-! W includes observed calls, each charged one unit. This version counts
those units once, with target W/2^100. All oracle reads through submissions
must also be included in W (or supplied through a proved verifier envelope). -/
set_option autoImplicit false
namespace ManySpend.Arithmetic
open ManySpend.Capacity

theorem conservative_local_quarter (n W : Nat) (hn : n ≤ 2^32) :
    localTotal n (repeatedBudget n W) (repeatedBudget n W) ≤
      ((W : ℚ)+n)/2^102 := by
  have nn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have wn : (0 : ℚ) ≤ W := Nat.cast_nonneg W
  have nc : (n : ℚ) ≤ 2^32 := by exact_mod_cast hn
  have nw := mul_le_mul_of_nonneg_right nc wn
  have ns := mul_le_mul_of_nonneg_right nc nn
  have hb : repeatedBudget n W ≤ (2^32 : ℚ)*W + providerReadCap*2^32*n := by
    unfold repeatedBudget phaseBudget
    nlinarith [show (0 : ℚ) ≤ providerReadCap from Nat.cast_nonneg _]
  unfold localTotal
  rw [providerReadCap_eq] at hb
  norm_num at hb ⊢
  linarith

/-- Correct work metric: the n observed honest calls are already in W.
This is pure arithmetic conditional on summed budgets and reuse estimates. -/
theorem counted_work_contract (n W : Nat) (hn : n ≤ 2^32) (hW : n ≤ W)
    {A B shared cross prog keys : ℚ}
    (hA : A ≤ repeatedBudget n W) (hB : B ≤ repeatedBudget n W)
    (reuse : shared + cross + prog + keys ≤ (W : ℚ)/2^101) :
    total n A B shared cross prog keys ≤ (W : ℚ)/2^100 := by
  have mono := total_mono n hA hB shared cross prog keys
  have h := conservative_local_quarter n W hn
  have nw : (n : ℚ) ≤ W := by exact_mod_cast hW
  unfold total at mono ⊢
  norm_num at h reuse ⊢
  linarith

/-- The conservative expression does NOT meet the contract for all n,W,
even when W includes all n calls and the reuse terms are zero. -/
theorem conservative_unbounded_false :
    ¬ (∀ n W : Nat, n ≤ W →
      conservativeTotal n W 0 0 0 0 ≤ (W : ℚ)/2^100) := by
  intro h
  have bad := h (2^40) (2^40) (by rfl)
  norm_num [conservativeTotal, total, localTotal, repeatedBudget, phaseBudget,
    providerReadCap_eq] at bad

end ManySpend.Arithmetic
#print axioms ManySpend.Arithmetic.conservative_local_quarter
#print axioms ManySpend.Arithmetic.counted_work_contract
#print axioms ManySpend.Arithmetic.conservative_unbounded_false
