import F2NightNumeratorDistance

/-! Even-index coefficient placement for the initial numerator. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWide.InitialForwardEncoderBaseV9
open AspisV5FriCircleEncoderDistance

variable {K : Type} [Field K]

/-- Copy the stored coefficients to even slots. Zero input produces no slots.
The loop has no field additions or products. -/
def sparseEvenRaw (p : CPolynomial.Raw K) : CPolynomial.Raw K :=
  Array.ofFn fun i : Fin (2 * p.size - 1) =>
    if i.val % 2 = 0 then p.coeff (i.val / 2) else 0

theorem sparseEvenRaw_size (p : CPolynomial.Raw K) :
    (sparseEvenRaw p).size = 2 * p.size - 1 := by
  simp [sparseEvenRaw]

theorem sparseEvenRaw_coeff (p : CPolynomial.Raw K) (i : Nat) :
    (sparseEvenRaw p).coeff i = if i % 2 = 0 then p.coeff (i / 2) else 0 := by
  by_cases hi : i < 2 * p.size - 1
  · simp [sparseEvenRaw, CPolynomial.Raw.coeff, Array.getD, hi]
  · have hp : i % 2 = 0 → p.size ≤ i / 2 := by omega
    by_cases he : i % 2 = 0
    · simp [sparseEvenRaw, CPolynomial.Raw.coeff, Array.getD, hi, he,
        Nat.not_lt.mpr (hp he)]
    · simp [sparseEvenRaw, CPolynomial.Raw.coeff, Array.getD, hi, he]

theorem sparseEven_value [BEq K] [LawfulBEq K] [DecidableEq K] [NeZero (2 : K)]
    [Algebra (ZMod AspisCircleGroupOrder.P) K] (p : CPolynomial K) :
    CPolynomial.ofArray (sparseEvenRaw p.val) = expandTwoC p := by
  apply CPolynomial.ringEquiv.injective
  change (CPolynomial.ofArray (sparseEvenRaw p.val)).toPoly = (expandTwoC p).toPoly
  rw [expandTwoC_toPoly]
  apply Polynomial.ext
  intro i
  have hleft : (CPolynomial.ofArray (sparseEvenRaw p.val)).toPoly.coeff i =
      if i % 2 = 0 then p.toPoly.coeff (i / 2) else 0 := by
    rw [← CPolynomial.coeff_toPoly, CPolynomial.coeff_ofArray]
    change (sparseEvenRaw p.val).coeff i = _
    rw [sparseEvenRaw_coeff, ← CPolynomial.coeff_toPoly]
  rw [hleft]
  by_cases he : i % 2 = 0
  · rw [ite_eq_left he, ← coeff_expand_two_even p.toPoly (i / 2)]
    congr 1
    omega
  · rw [ite_eq_right he, ← coeff_expand_two_odd p.toPoly (i / 2)]
    congr 1
    omega

#print axioms sparseEvenRaw_size
#print axioms sparseEvenRaw_coeff
#print axioms sparseEven_value

end AspisE2E.F2Night
