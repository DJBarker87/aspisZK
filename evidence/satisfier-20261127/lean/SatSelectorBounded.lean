import SatTerminalPole
import CompilerRowInactive26c
import ValidJoin47e

noncomputable section
namespace PTOP.Satisfier.NativePole
open I3 I2 Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/- The source lemmas mask_path_eval26/mask_sum_eval26/active_eval_bool26
use PlatformWord64 only to preserve indices below sixteen through a cast.
These strengthened versions use the core pointer-width lower bound instead.
The opaque trailing-zero function's semantic contract remains explicit. -/
theorem mask_path_eval_bounded (trailing : StdU16TrailingZerosAdopted16Nov)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact) (comp : Bool) :
    ∀ mask : U16, (maskPathPolynomial p comp mask).eval x =
      (if comp then -1 else 1) * ∑ i ∈ Finset.range 16, (if mask.val.testBit i then (p i).eval x else 0) := by
  intro mask
  induction mask using (measure (fun m : U16 => m.val)).wf.induction with
  | h mask ih =>
    rw [maskPathPolynomial]
    by_cases hm : mask = 0#u16
    · have h0 : mask.val = 0 := by subst hm; rfl
      simp [hm, h0]
    · rw [dif_neg hm]
      dsimp only
      have hne : mask.val ≠ 0 := fun h => hm (UScalar.eq_of_val_eq (by simpa using h))
      obtain ⟨n, hn, _, hnz⟩ := trailing mask
      obtain ⟨hn16, hk, hlow⟩ := hnz hne
      rw [successfulValue_eq _ n hn]
      have hcast : (UScalar.cast .Usize n).val = n.val := by
        rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq]
        apply Nat.mod_eq_of_lt
        have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
        omega
      rw [hcast]
      have iht := ih (maskTail mask) (maskTail_decreases mask hm)
      have hsum : ∀ i, (if mask.val.testBit i then (p i).eval x else 0) =
          (if i = n.val then (p i).eval x else 0) +
          (if (maskTail mask).val.testBit i then (p i).eval x else 0) := by
        intro i
        rw [maskTail_val26, tail_bit26 n.val mask.val hk hlow i]
        by_cases hik : i = n.val
        · subst hik; simp [hk]
        · by_cases hb : mask.val.testBit i = true <;> simp [hik, hb]
      have hs : ∑ i ∈ Finset.range 16, (if mask.val.testBit i then (p i).eval x else 0) =
          (p n.val).eval x + ∑ i ∈ Finset.range 16, (if (maskTail mask).val.testBit i then (p i).eval x else 0) := by
        rw [Finset.sum_congr rfl (fun i _ => hsum i), Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [hn16]
      rw [hs]
      cases comp <;> simp [Polynomial.eval_add, iht] <;> ring

theorem mask_sum_eval_bounded (trailing : StdU16TrailingZerosAdopted16Nov)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hone : ∑ i ∈ Finset.range 16, (p i).eval x = 1) (mask : U16) :
    (maskSumPolynomial p mask).eval x =
      ∑ i ∈ Finset.range 16, (if mask.val.testBit i then (p i).eval x else 0) := by
  unfold maskSumPolynomial
  dsimp only
  split_ifs
  · rw [Polynomial.eval_add, mask_path_eval_bounded trailing p x true]
    have hc : ∀ i ∈ Finset.range 16, (if (~~~mask).val.testBit i then (p i).eval x else 0) =
        (p i).eval x - (if mask.val.testBit i then (p i).eval x else 0) := by
      intro i hi
      have hi16 : i < 16 := Finset.mem_range.mp hi
      rw [u16_not_bit26]
      by_cases hb : mask.val.testBit i = true <;> simp [hb, hi16]
    rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, hone]
    simp
  · rw [mask_path_eval_bounded trailing p x false]
    simp

theorem active_eval_bounded (trailing : StdU16TrailingZerosAdopted16Nov)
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
          mask_sum_eval_bounded trailing _ x hone]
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


theorem active44_from_trailing (trailing : StdU16TrailingZerosAdopted16Nov) : active44 = 1 := by
  unfold active44
  rw [active_eval_bounded trailing coord44 0 44 (by omega) point44_coordinates]
  have hb : (activeRowMasks[44/16]!).val.testBit (44%16) = true := by
    rw [show 44/16 = (2 : Fin 64).val from rfl, active_masks_model47]
    change (6145 : Nat).testBit 12 = true
    decide
  rw [hb]
  rfl

#print axioms mask_path_eval_bounded
#print axioms mask_sum_eval_bounded
#print axioms active_eval_bounded
#print axioms active44_from_trailing
end PTOP.Satisfier.NativePole
end
