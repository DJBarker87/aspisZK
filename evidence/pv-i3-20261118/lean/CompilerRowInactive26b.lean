import CompilerRowInactive26a
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem u16_not_bit26 (m : U16) (i : Nat) :
    (~~~m).val.testBit i = (decide (i < 16) && !m.val.testBit i) := by
  have e1 : (~~~m).val = (~~~m.bv).toNat := rfl
  have e2 : m.val = m.bv.toNat := rfl
  rw [e1, e2, BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_not]

theorem mask_path_eval26 (platform : I1.PlatformWord64) (trailing : StdU16TrailingZerosAdopted16Nov)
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
      have hp : System.Platform.numBits = 64 := platform
      have hcast : (UScalar.cast .Usize n).val = n.val := by
        rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, hp]
        exact Nat.mod_eq_of_lt (by omega)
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

theorem mask_sum_eval26 (platform : I1.PlatformWord64) (trailing : StdU16TrailingZerosAdopted16Nov)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hone : ∑ i ∈ Finset.range 16, (p i).eval x = 1) (mask : U16) :
    (maskSumPolynomial p mask).eval x =
      ∑ i ∈ Finset.range 16, (if mask.val.testBit i then (p i).eval x else 0) := by
  unfold maskSumPolynomial
  dsimp only
  split_ifs
  · rw [Polynomial.eval_add, mask_path_eval26 platform trailing p x true]
    have hc : ∀ i ∈ Finset.range 16, (if (~~~mask).val.testBit i then (p i).eval x else 0) =
        (p i).eval x - (if mask.val.testBit i then (p i).eval x else 0) := by
      intro i hi
      have hi16 : i < 16 := Finset.mem_range.mp hi
      rw [u16_not_bit26]
      by_cases hb : mask.val.testBit i = true <;> simp [hb, hi16]
    rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, hone]
    simp
  · rw [mask_path_eval26 platform trailing p x false]
    simp

#print axioms mask_path_eval26
#print axioms mask_sum_eval26
end I3
