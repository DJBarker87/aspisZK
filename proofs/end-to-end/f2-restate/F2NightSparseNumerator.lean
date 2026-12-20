import F2NightSparseExpand
import F2NightPreparedLifts

/-! Finish the prepared numerator with sparse positioning and a padded sum. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9 AspisV5FriCircleEncoderDistance

variable {K : Type} [Field K] [BEq K] [LawfulBEq K]

/-- Scale only the stored coefficients, then expand and shift the slots by one. -/
def sparseOddRaw (p : CPolynomial.Raw K) : CPolynomial.Raw K :=
  (sparseEvenRaw (p.smul 2)).mulPowX 1

omit [BEq K] [LawfulBEq K] in
theorem sparseOddRaw_size (p : CPolynomial.Raw K) :
    (sparseOddRaw p).size = 1 + (2 * p.size - 1) := by
  simp [sparseOddRaw, CPolynomial.Raw.mulPowX, sparseEvenRaw_size, CPolynomial.Raw.smul]

theorem sparseOddRaw_value [DecidableEq K] [NeZero (2 : K)]
    [Algebra (ZMod AspisCircleGroupOrder.P) K] (p : CPolynomial K) :
    CPolynomial.ofArray (sparseOddRaw p.val) =
      (CPolynomial.C (2 : K) * CPolynomial.X) * expandTwoC p := by
  apply CPolynomial.ringEquiv.injective
  change (CPolynomial.ofArray (sparseOddRaw p.val)).toPoly =
    ((CPolynomial.C (2 : K) * CPolynomial.X) * expandTwoC p).toPoly
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.C_toPoly, CPolynomial.X_toPoly, expandTwoC_toPoly]
  apply Polynomial.ext
  intro i
  rw [← CPolynomial.coeff_toPoly, CPolynomial.coeff_ofArray]
  change (sparseOddRaw p.val).coeff i = _
  rw [sparseOddRaw, CPolynomial.Raw.coeff_mulPowX, sparseEvenRaw_coeff,
    CPolynomial.Raw.smul_coeff]
  by_cases he : i % 2 = 0
  · have hi : i = 2 * (i / 2) := by omega
    have hcoeff := coeff_scaledX_expand_two_even p.toPoly (i / 2)
    rw [← hi] at hcoeff
    rw [hcoeff]
    by_cases hz : i < 1
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right (show (i - 1) % 2 ≠ 0 by omega)]
  · have hi : i = 2 * (i / 2) + 1 := by omega
    have hcoeff := coeff_scaledX_expand_two_odd p.toPoly (i / 2)
    conv at hcoeff => lhs; rw [← hi]
    rw [hcoeff,
      ite_eq_right (show ¬ i < 1 by omega),
      ite_eq_left (show (i - 1) % 2 = 0 by omega),
      show (i - 1) / 2 = i / 2 by omega, ← CPolynomial.coeff_toPoly]

/-- The result, scalar product count and padded coefficient addition count.
Expansion writes zeros or copies. The change of index for the shift is
separate from the scalar map over the original odd coefficients. -/
def finishNumeratorWork (even odd : CPolynomial K) : CPolynomial K × Nat × Nat :=
  let raw := (sparseEvenRaw even.val).addRaw (sparseOddRaw odd.val)
  (CPolynomial.ofArray raw, odd.val.size, raw.size)

theorem finishNumeratorWork_value [DecidableEq K] [NeZero (2 : K)]
    [Algebra (ZMod AspisCircleGroupOrder.P) K] (even odd : CPolynomial K) :
    (finishNumeratorWork even odd).1 =
      expandTwoC even + (CPolynomial.C (2 : K) * CPolynomial.X) * expandTwoC odd := by
  rw [← sparseEven_value, ← sparseOddRaw_value]
  apply CPolynomial.ringEquiv.injective
  apply Polynomial.ext
  intro i
  simp only [CPolynomial.ringEquiv_apply, ← CPolynomial.coeff_toPoly,
    CPolynomial.coeff_add, CPolynomial.coeff_ofArray, finishNumeratorWork]
  exact CPolynomial.Raw.add_coeff? _ _ _

theorem finishNumeratorWork_counts (even odd : CPolynomial K) :
    let out := finishNumeratorWork even odd
    out.2.1 = odd.val.size ∧
      out.2.2 = max (2 * even.val.size - 1) (1 + (2 * odd.val.size - 1)) ∧
      out.1.val.size ≤ out.2.2 := by
  refine ⟨rfl, ?_, CPolynomial.Raw.Trim.size_le_size _⟩
  simp only [finishNumeratorWork, CPolynomial.Raw.add_size, sparseEvenRaw_size, sparseOddRaw_size]

#print axioms sparseOddRaw_size
#print axioms sparseOddRaw_value
#print axioms finishNumeratorWork_value
#print axioms finishNumeratorWork_counts

end AspisE2E.F2Night
