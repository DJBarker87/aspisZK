import F2NightLiftTable

/-! Meter the terms and padded additions of the fractional lift. -/
set_option autoImplicit false

namespace AspisE2E.F2Night

open CompPoly AspisWide.InitialForwardEncoderBaseV9

variable {K : Type} [Field K] [BEq K] [LawfulBEq K]

/-- Read both powers from supplied tables. Keep the multiplication order
of the fractional lift, including the constant-coefficient product. -/
def liftTermWork (minus plus : Array (CPolynomial K)) (p : CPolynomial K) (d i : Nat) :
    CPolynomial K × Nat × Nat :=
  let scaled := polynomialMulWork (CPolynomial.C (p.coeff i)) (minus.getD i 0)
  let out := polynomialMulWork scaled.1 (plus.getD (d - i) 0)
  (out.1, scaled.2.1 + out.2.1, scaled.2.2 + out.2.2)

def liftFoldWork (minus plus : Array (CPolynomial K)) (p : CPolynomial K) (d : Nat) :
    Nat → CPolynomial K × Nat × Nat
  | 0 => (0, 0, 0)
  | n + 1 =>
    let prev := liftFoldWork minus plus p d n
    let term := liftTermWork minus plus p d n
    (prev.1 + term.1, prev.2.1 + term.2.1,
      prev.2.2 + term.2.2 + max prev.1.val.size term.1.val.size)

theorem liftFoldWork_value (p : CPolynomial K) (d limit n : Nat)
    (hd : d ≤ limit) (hn : n ≤ d + 1) :
    let minus := (liftPowerTable (1 - CPolynomial.X : CPolynomial K) limit).1
    let plus := (liftPowerTable (1 + CPolynomial.X : CPolynomial K) limit).1
    (liftFoldWork minus plus p d n).1 =
      ∑ i ∈ Finset.range n, CPolynomial.C (p.coeff i) *
        (1 - CPolynomial.X) ^ i * (1 + CPolynomial.X) ^ (d - i) := by
  induction n with
  | zero => simp only [liftFoldWork, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [liftFoldWork, ih (by omega), liftTermWork, polynomialMulWork_value,
      liftPowerTable_getD _ _ n (by omega : n ≤ limit),
      liftPowerTable_getD _ _ (d - n) (by omega : d - n ≤ limit)]

/-- The first product has width at most i+1. The second combines widths
i+1 and d-i+1, so the result fits in d+1 coefficients. -/
theorem liftTermWork_counts (minus plus : Array (CPolynomial K)) (p : CPolynomial K)
    (d i : Nat) (hi : i ≤ d)
    (hm : (minus.getD i 0).val.size ≤ i + 1)
    (hp : (plus.getD (d - i) 0).val.size ≤ d - i + 1) :
    let out := liftTermWork minus plus p d i
    out.1.val.size ≤ d + 1 ∧
      out.2.1 ≤ (i + 1) + (i + 1) * (d - i + 1) ∧
      out.2.2 ≤ (i + 1) + (i + 1) * (d + 1) := by
  let c := CPolynomial.C (p.coeff i)
  let left := minus.getD i 0
  let right := plus.getD (d - i) 0
  let scaled := polynomialMulWork c left
  let out := polynomialMulWork scaled.1 right
  change left.val.size ≤ i + 1 at hm
  change right.val.size ≤ d - i + 1 at hp
  have hc : c.val.size ≤ 1 :=
    (CPolynomial.Raw.Trim.size_le_size _).trans (by rfl)
  have hsl : c.val.size + left.val.size - 1 ≤ i + 1 := by omega
  have hs : scaled.1.val.size ≤ i + 1 := by
    rw [polynomialMulWork_value]
    exact (polynomialMulWork_size c left).trans hsl
  have hol : scaled.1.val.size + right.val.size - 1 ≤ d + 1 := by omega
  have ho : out.1.val.size ≤ d + 1 := by
    rw [polynomialMulWork_value]
    exact (polynomialMulWork_size scaled.1 right).trans hol
  obtain ⟨hsm, hsa⟩ := polynomialMulWork_counts c left
  obtain ⟨hom, hoa⟩ := polynomialMulWork_counts scaled.1 right
  have hsm' : scaled.2.1 ≤ i + 1 := hsm.le.trans (by simpa using Nat.mul_le_mul hc hm)
  have hsa' : scaled.2.2 ≤ i + 1 := hsa.trans (by simpa using Nat.mul_le_mul hc hsl)
  exact ⟨ho, Nat.add_le_add hsm' (hom.le.trans (Nat.mul_le_mul hs hp)),
    Nat.add_le_add hsa' (hoa.trans (Nat.mul_le_mul hs hol))⟩

theorem liftFoldWork_counts (p : CPolynomial K) (d limit n : Nat)
    (hd : d ≤ limit) (hn : n ≤ d + 1) :
    let minus := (liftPowerTable (1 - CPolynomial.X : CPolynomial K) limit).1
    let plus := (liftPowerTable (1 + CPolynomial.X : CPolynomial K) limit).1
    let out := liftFoldWork minus plus p d n
    out.1.val.size ≤ d + 1 ∧
      out.2.1 ≤ n * ((d + 1) + (d + 1) * (d + 1)) ∧
      out.2.2 ≤ n * ((d + 1) + (d + 1) * (d + 1) + (d + 1)) := by
  let minus := (liftPowerTable (1 - CPolynomial.X : CPolynomial K) limit).1
  let plus := (liftPowerTable (1 + CPolynomial.X : CPolynomial K) limit).1
  induction n with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
    let prev := liftFoldWork minus plus p d n
    let term := liftTermWork minus plus p d n
    have hm : (minus.getD n 0).val.size ≤ n + 1 := by
      rw [liftPowerTable_getD _ _ n (by omega : n ≤ limit)]
      exact liftPower_width _ liftMinus_width n
    have hp : (plus.getD (d - n) 0).val.size ≤ d - n + 1 := by
      rw [liftPowerTable_getD _ _ (d - n) (by omega : d - n ≤ limit)]
      exact liftPower_width _ liftPlus_width (d - n)
    obtain ⟨hv, hmul, hadd⟩ := ih (by omega)
    obtain ⟨ht, htm, hta⟩ := liftTermWork_counts minus plus p d n (by omega) hm hp
    have hcap : max prev.1.val.size term.1.val.size ≤ d + 1 := max_le hv ht
    have hsize : (prev.1 + term.1).val.size ≤ d + 1 := by
      change (prev.1.val.addRaw term.1.val).trim.size ≤ _
      apply (CPolynomial.Raw.Trim.size_le_size _).trans
      rwa [CPolynomial.Raw.add_size]
    have htm' := htm.trans (Nat.add_le_add (show n + 1 ≤ d + 1 by omega)
      (Nat.mul_le_mul (show n + 1 ≤ d + 1 by omega) (show d - n + 1 ≤ d + 1 by omega)))
    have hta' := hta.trans (Nat.add_le_add (show n + 1 ≤ d + 1 by omega)
      (Nat.mul_le_mul_right (d + 1) (show n + 1 ≤ d + 1 by omega)))
    simp only [liftFoldWork, Nat.add_mul n 1, Nat.one_mul]
    exact ⟨hsize, Nat.add_le_add hmul htm', by
      rw [Nat.add_assoc prev.2.2]
      exact Nat.add_le_add hadd (Nat.add_le_add hta' hcap)⟩

#print axioms liftFoldWork_value
#print axioms liftTermWork_counts
#print axioms liftFoldWork_counts

end AspisE2E.F2Night
