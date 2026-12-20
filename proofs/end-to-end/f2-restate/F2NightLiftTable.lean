import F2NightRawConvolution

/-! A linear-base power table for the two fractional lifts. -/
set_option autoImplicit false

namespace AspisE2E.F2Night

open CompPoly

variable {K : Type} [Field K] [BEq K] [LawfulBEq K]

/-- Store powers from zero through n. Putting the linear factor on the
left bounds the number of padded additions by two passes per step. -/
def liftPowerTable (base : CPolynomial K) : Nat → Array (CPolynomial K) × Nat × Nat
  | 0 => (#[1], 0, 0)
  | n + 1 =>
    let prev := liftPowerTable base n
    let step := polynomialMulWork base (prev.1.getD n 0)
    (prev.1.push step.1, prev.2.1 + step.2.1, prev.2.2 + step.2.2)

theorem liftPowerTable_size (base : CPolynomial K) (n : Nat) :
    (liftPowerTable base n).1.size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [liftPowerTable, Array.size_push, ih]

private theorem liftGetD_push {A : Type} (a : Array A) (v d : A) (i : Nat) :
    (a.push v).getD i d = if i = a.size then v else a.getD i d := by
  by_cases hlt : i < a.size
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hlt, Nat.ne_of_lt hlt]
  · by_cases he : i = a.size <;>
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hlt, he]

theorem liftPowerTable_getD (base : CPolynomial K) (n i : Nat) (hi : i ≤ n) :
    (liftPowerTable base n).1.getD i 0 = base ^ i := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [liftPowerTable, Array.getD_eq_getD_getElem?]
  | succ n ih =>
    simp only [liftPowerTable, liftGetD_push, liftPowerTable_size]
    split
    · rename_i he
      subst i
      rw [ih n (Nat.le_refl n), polynomialMulWork_value, pow_succ']
    · exact ih i (by omega)

omit [BEq K] [LawfulBEq K] in
private theorem liftCoeffSize_le (p : CPolynomial K) : p.val.size ≤ p.natDegree + 1 := by
  unfold CPolynomial.natDegree
  cases p.val.size with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.le_refl _

theorem liftPower_width (base : CPolynomial K) (hb : base.val.size ≤ 2) (n : Nat) :
    (base ^ n).val.size ≤ n + 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply (liftCoeffSize_le _).trans
    rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_one, Polynomial.natDegree_one]
  | succ n ih =>
    rw [pow_succ']
    exact (polynomialMulWork_size _ _).trans (by omega)

theorem liftPowerTable_counts (base : CPolynomial K) (hb : base.val.size ≤ 2) (n : Nat) :
    (liftPowerTable base n).2.1 ≤ n * (n + 1) ∧
      (liftPowerTable base n).2.2 ≤ n * (n + 3) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    let p := (liftPowerTable base n).1.getD n 0
    have hp : p.val.size ≤ n + 1 := by
      rw [show p = base ^ n from liftPowerTable_getD base n n (Nat.le_refl _)]
      exact liftPower_width base hb n
    have ⟨hm, ha⟩ := polynomialMulWork_counts base p
    have hm' : (polynomialMulWork base p).2.1 ≤ 2 * (n + 1) :=
      hm.le.trans (Nat.mul_le_mul hb hp)
    have ha' : (polynomialMulWork base p).2.2 ≤ 2 * (n + 2) :=
      ha.trans (Nat.mul_le_mul hb (show base.val.size + p.val.size - 1 ≤ n + 2 by omega))
    simp only [liftPowerTable]
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
      show (n + 1) * (n + 1 + 3) = n * (n + 3) + 2 * (n + 2) by ring]
    exact ⟨Nat.add_le_add ih.1 hm', Nat.add_le_add ih.2 ha'⟩

theorem liftMinus_width : ((1 : CPolynomial K) - CPolynomial.X).val.size ≤ 2 := by
  apply (liftCoeffSize_le _).trans
  rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_sub,
    CPolynomial.toPoly_one, CPolynomial.X_toPoly]
  have h := Polynomial.natDegree_sub_le (1 : Polynomial K) Polynomial.X
  rw [Polynomial.natDegree_one, Polynomial.natDegree_X] at h
  exact Nat.add_le_add_right h 1

theorem liftPlus_width : ((1 : CPolynomial K) + CPolynomial.X).val.size ≤ 2 := by
  apply (liftCoeffSize_le _).trans
  rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_add,
    CPolynomial.toPoly_one, CPolynomial.X_toPoly]
  have h := Polynomial.natDegree_add_le (1 : Polynomial K) Polynomial.X
  rw [Polynomial.natDegree_one, Polynomial.natDegree_X] at h
  exact Nat.add_le_add_right h 1

#print axioms liftPowerTable_size
#print axioms liftPowerTable_getD
#print axioms liftPower_width
#print axioms liftPowerTable_counts
#print axioms liftMinus_width
#print axioms liftPlus_width

end AspisE2E.F2Night
