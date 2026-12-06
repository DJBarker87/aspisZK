import CompilerRowInactive26b
import CompilerRowCopyRegistry25
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open I2
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem sel_bool26 (p : Nat → QM31Exact) : ∀ k R, R < 2^k →
    (∀ i, i < k → p i = if (R / 2^(k-1-i)) % 2 = 0 then 0 else 1) →
    ∀ r, selectorTree p k r = if r = R then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro R hR _ r
    have : R = 0 := by simpa using hR
    subst this
    simp [selectorTree]
  | succ k ih =>
    intro R hR hp r
    have hR2 : R / 2 < 2^k := by rw [pow_succ] at hR; omega
    have h2 : ∀ i, i < k → p i = if ((R/2) / 2^(k-1-i)) % 2 = 0 then 0 else 1 := by
      intro i hi
      rw [hp i (by omega), Nat.div_div_eq_div_mul]
      have : k + 1 - 1 - i = (k-1-i) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have hk : p k = if R % 2 = 0 then 0 else 1 := by
      rw [hp k (by omega)]; simp
    simp only [selectorTree]
    rw [ih (R/2) hR2 h2 (r/2), hk]
    by_cases h1 : r / 2 = R / 2 <;> by_cases h3 : r % 2 = 0 <;> by_cases h4 : R % 2 = 0 <;>
      simp [h1, h3, h4] <;> omega

theorem bit_low26 (r0 a : Nat) (ha : a < 4) : (r0 % 16 / 2^a) % 2 = (r0 / 2^a) % 2 := by
  interval_cases a <;> omega

/-- Every active-table bit sits on a row that some scheduled copy link reads (decided). -/
theorem active_table_endpoints26 : ∀ b, b < 64 → ∀ L, L < 16 →
    (activeRowMasks[b]!).val.testBit L = true →
    ∃ x ∈ forestModelRows10, 16*b+L = x.producer_row.val ∨ 16*b+L = x.consumer_row.val := by
  decide +kernel

theorem active_eval_bool26 (platform : I1.PlatformWord64) (trailing : StdU16TrailingZerosAdopted16Nov)
    (point : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2^(9-i)) % 2 = 0 then 0 else 1) :
    (activePrefixPolynomial (pointHighPolynomial point) (pointLowPolynomial point) 64).eval x =
      if (activeRowMasks[r0/16]!).val.testBit (r0 % 16) then 1 else 0 := by
  have hH : ∀ b, (pointHighPolynomial point b).eval x = if b = r0/16 then 1 else 0 := by
    intro b
    unfold pointHighPolynomial
    rw [selectorTree_eval]
    apply sel_bool26 _ 6 (r0/16) (by omega)
    intro i hi
    rw [hp i (by omega), Nat.div_div_eq_div_mul]
    have : 16 * 2^(6-1-i) = 2^(9-i) := by
      have : 9 - i = 4 + (6-1-i) := by omega
      rw [this, pow_add]; norm_num
    rw [this]
  have hL : ∀ j, (pointLowPolynomial point j).eval x = if j = r0 % 16 then 1 else 0 := by
    intro j
    unfold pointLowPolynomial
    rw [selectorTree_eval]
    apply sel_bool26 _ 4 (r0 % 16) (by omega)
    intro i hi
    rw [hp (6+i) (by omega)]
    have : 9 - (6+i) = 4 - 1 - i := by omega
    rw [this, bit_low26 r0 (4-1-i) (by omega)]
  have hone : ∑ i ∈ Finset.range 16, (pointLowPolynomial point i).eval x = 1 := by
    rw [Finset.sum_congr rfl (fun i _ => hL i), Finset.sum_ite_eq']
    simp [show r0 % 16 < 16 by omega]
  unfold activePrefixPolynomial
  rw [Polynomial.eval_finsetSum]
  have hcell : ∀ b ∈ Finset.range 64, (activeCellPolynomial (pointHighPolynomial point) (pointLowPolynomial point) b).eval x =
      if b = r0/16 then (if (activeRowMasks[b]!).val.testBit (r0 % 16) then 1 else 0) else 0 := by
    intro b _
    unfold activeCellPolynomial
    by_cases hb : b = r0/16
    · subst hb
      by_cases hm : activeRowMasks[r0/16]! = 0#u16
      · have h0 : (activeRowMasks[r0/16]!).val = 0 := by rw [hm]; rfl
        simp [hm, h0]
      · simp only [bne_iff_ne, ne_eq, hm, not_false_eq_true, ↓reduceIte, Polynomial.eval_mul, hH,
          mask_sum_eval26 platform trailing _ x hone]
        simp only [hL]
        rw [Finset.sum_congr rfl (fun i _ => (by rw [show (if (activeRowMasks[r0/16]!).val.testBit i then (if i = r0 % 16 then (1:QM31Exact) else 0) else 0) =
          (if i = r0 % 16 then (if (activeRowMasks[r0/16]!).val.testBit (r0 % 16) then 1 else 0) else 0) by
            by_cases hi : i = r0 % 16 <;> simp [hi]] : _ = _)), Finset.sum_ite_eq']
        simp [show r0 % 16 < 16 by omega]
    · rw [if_neg hb]
      split_ifs
      · rw [Polynomial.eval_mul, hH]; simp [hb]
      · simp
  rw [Finset.sum_congr rfl hcell, Finset.sum_ite_eq']
  simp [show r0/16 < 64 by omega]

theorem active_zero_of_not_endpoint26 (platform : I1.PlatformWord64) (trailing : StdU16TrailingZerosAdopted16Nov)
    (point : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2^(9-i)) % 2 = 0 then 0 else 1)
    (hne : ¬ ∃ y ∈ forestModelRows10, r0 = y.producer_row.val ∨ r0 = y.consumer_row.val) :
    (activePrefixPolynomial (pointHighPolynomial point) (pointLowPolynomial point) 64).eval x = 0 := by
  rw [active_eval_bool26 platform trailing point x r0 hr0 hp]
  split_ifs with h
  · exfalso
    apply hne
    have := active_table_endpoints26 (r0/16) (by omega) (r0 % 16) (by omega) h
    have e : 16 * (r0/16) + r0 % 16 = r0 := by omega
    rwa [e] at this
  · rfl

#print axioms sel_bool26
#print axioms active_table_endpoints26
#print axioms active_eval_bool26
#print axioms active_zero_of_not_endpoint26
end I3
