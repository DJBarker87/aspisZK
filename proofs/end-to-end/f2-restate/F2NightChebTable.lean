import F2NightRawConvolution

/-! A shared table for the power-of-two Chebyshev factors. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly AspisWide.NaturalBasisComputable

variable {K : Type} [Field K] [BEq K] [LawfulBEq K]

omit [BEq K] [LawfulBEq K] in
private theorem coeffSize_le_degree (p : CPolynomial K) : p.val.size ≤ p.natDegree + 1 := by
  unfold CPolynomial.natDegree
  cases p.val.size with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.le_refl _

theorem chebPow_width [DecidableEq K] [NeZero (2 : K)] (b : Nat) :
    (cChebPow (K := K) b).val.size ≤ 2 ^ b + 1 := by
  apply (coeffSize_le_degree _).trans
  rw [CPolynomial.natDegree_toPoly, cChebPow_toPoly, Polynomial.Chebyshev.natDegree_T]
  simp

private theorem const_width (x : K) : (CPolynomial.C x).val.size ≤ 1 :=
  (CPolynomial.Raw.Trim.size_le_size _).trans (by rfl)

/-- The two convolutions and padded addition of the Chebyshev doubling
step. The subtrahend has width at most one, so the step also pays for at
most one coefficient negation. -/
def chebStepWork (p : CPolynomial K) : CPolynomial K × Nat × Nat :=
  let scaled := polynomialMulWork (CPolynomial.C 2) p
  let square := polynomialMulWork scaled.1 p
  let one := CPolynomial.C (1 : K)
  (square.1 - one, scaled.2.1 + square.2.1,
    scaled.2.2 + square.2.2 + max square.1.val.size one.val.size)

theorem chebStepWork_value (p : CPolynomial K) :
    (chebStepWork p).1 = (CPolynomial.C 2 * p) * p - CPolynomial.C 1 := by
  simp only [chebStepWork, polynomialMulWork_value]

theorem chebStepWork_counts (p : CPolynomial K) (hp : p.val.size ≤ 129) :
    (chebStepWork p).2.1 ≤ 16770 ∧ (chebStepWork p).2.2 ≤ 33539 := by
  let two := CPolynomial.C (2 : K)
  let scaled := polynomialMulWork two p
  let square := polynomialMulWork scaled.1 p
  have ht : two.val.size ≤ 1 := const_width _
  have hs : scaled.1.val.size ≤ 129 := by
    rw [polynomialMulWork_value]
    exact (polynomialMulWork_size _ _).trans (by omega)
  have hq : square.1.val.size ≤ 257 := by
    rw [polynomialMulWork_value]
    exact (polynomialMulWork_size _ _).trans (by omega)
  have ho : (CPolynomial.C (1 : K)).val.size ≤ 1 := const_width _
  have hsum : max square.1.val.size (CPolynomial.C (1 : K)).val.size ≤ 257 :=
    max_le hq (by omega)
  have ⟨hm₁, ha₁⟩ := polynomialMulWork_counts two p
  have ⟨hm₂, ha₂⟩ := polynomialMulWork_counts scaled.1 p
  have hm₁' : scaled.2.1 ≤ 129 := hm₁.le.trans (Nat.mul_le_mul ht hp)
  have ha₁' : scaled.2.2 ≤ 129 := ha₁.trans (Nat.mul_le_mul ht
    (show two.val.size + p.val.size - 1 ≤ 129 by omega))
  have hm₂' : square.2.1 ≤ 129 * 129 := hm₂.le.trans (Nat.mul_le_mul hs hp)
  have ha₂' : square.2.2 ≤ 129 * 257 := ha₂.trans (Nat.mul_le_mul hs
    (show scaled.1.val.size + p.val.size - 1 ≤ 257 by omega))
  change scaled.2.1 + square.2.1 ≤ _ ∧
    scaled.2.2 + square.2.2 + max square.1.val.size (CPolynomial.C (1 : K)).val.size ≤ _
  exact ⟨by omega, by omega⟩

/-- Build entries zero through n. Each stage reads the previous power once
and appends the doubled power to the shared array. -/
def chebTableWork : Nat → Array (CPolynomial K) × Nat × Nat
  | 0 => (#[CPolynomial.X], 0, 0)
  | n + 1 =>
    let prev := chebTableWork n
    let step := chebStepWork (prev.1.getD n 0)
    (prev.1.push step.1, prev.2.1 + step.2.1, prev.2.2 + step.2.2)

theorem chebTableWork_size (n : Nat) : (chebTableWork (K := K) n).1.size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chebTableWork, Array.size_push, ih]

private theorem getD_push {A : Type} (a : Array A) (v d : A) (i : Nat) :
    (a.push v).getD i d = if i = a.size then v else a.getD i d := by
  by_cases hlt : i < a.size
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hlt, Nat.ne_of_lt hlt]
  · by_cases he : i = a.size <;>
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hlt, he]

theorem chebTableWork_getD [DecidableEq K] [NeZero (2 : K)]
    (n i : Nat) (hi : i ≤ n) :
    (chebTableWork (K := K) n).1.getD i 0 = cChebPow i := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    simp only [chebTableWork, getD_push, chebTableWork_size]
    split
    · rename_i he
      subst i
      rw [ih n (Nat.le_refl n), chebStepWork_value, cChebPow]
    · rw [ih i (by omega)]

theorem chebTableWork_counts [DecidableEq K] [NeZero (2 : K)]
    (n : Nat) (hn : n ≤ 8) :
    (chebTableWork (K := K) n).2.1 ≤ n * 16770 ∧
    (chebTableWork (K := K) n).2.2 ≤ n * 33539 := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    have hb : 2 ^ n ≤ (128 : Nat) := Nat.pow_le_pow_right (by decide) (show n ≤ 7 by omega)
    have hwidth : ((chebTableWork (K := K) n).1.getD n 0).val.size ≤ 129 := by
      rw [chebTableWork_getD _ _ (Nat.le_refl _)]
      exact (chebPow_width n).trans (by omega)
    obtain ⟨hm, ha⟩ := ih (by omega)
    obtain ⟨hsm, hsa⟩ := chebStepWork_counts _ hwidth
    simp only [chebTableWork, Nat.add_mul, Nat.one_mul]
    exact ⟨Nat.add_le_add hm hsm, Nat.add_le_add ha hsa⟩

#print axioms chebPow_width
#print axioms chebStepWork_value
#print axioms chebStepWork_counts
#print axioms chebTableWork_size
#print axioms chebTableWork_getD
#print axioms chebTableWork_counts

end AspisE2E.F2Night
