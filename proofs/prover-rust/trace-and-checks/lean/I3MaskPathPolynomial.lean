import I3ResultValue
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Only fixed public mask control depends on native bit-count calls. No
semantic bit-count law is used by this degree attachment. -/
def maskPathPolynomial (p : Nat → Polynomial QM31Exact) (complement : Bool) (mask : U16) : Polynomial QM31Exact :=
  if hm : mask=0#u16 then 0 else
    let term := p (UScalar.cast .Usize (successfulValue (core.num.U16.trailing_zeros mask))).val
    (if complement then -term else term)+maskPathPolynomial p complement (maskTail mask)
termination_by mask.val
decreasing_by exact maskTail_decreases mask hm

theorem maskPathPolynomial_degree (p : Nat → Polynomial QM31Exact) (d : Nat)
    (hp : ∀ i, (p i).natDegree≤d) (complement : Bool) (mask : U16) :
    (maskPathPolynomial p complement mask).natDegree≤d := by
  induction mask using (measure (fun m : U16 => m.val)).wf.induction with
  | h mask ih =>
    rw [maskPathPolynomial]
    by_cases hm : mask=0#u16
    · simp only [hm,↓reduceDIte,Polynomial.natDegree_zero]; exact Nat.zero_le _
    · rw [dif_neg hm]
      dsimp only
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · split_ifs
        · simpa only [Polynomial.natDegree_neg] using hp _
        · exact hp _
      · exact ih (maskTail mask) (maskTail_decreases mask hm)

def maskSumPolynomial (p : Nat → Polynomial QM31Exact) (mask : U16) : Polynomial QM31Exact :=
  let count := successfulValue (core.num.U16.count_ones mask)
  if count>8#u32 then 1+maskPathPolynomial p true (~~~mask) else maskPathPolynomial p false mask

theorem maskSumPolynomial_degree (p : Nat → Polynomial QM31Exact) (d : Nat)
    (hp : ∀ i, (p i).natDegree≤d) (mask : U16) : (maskSumPolynomial p mask).natDegree≤d := by
  dsimp only [maskSumPolynomial]
  split_ifs
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (maskPathPolynomial_degree p d hp true _))
  · exact maskPathPolynomial_degree p d hp false mask

#print axioms maskPathPolynomial_degree
#print axioms maskSumPolynomial_degree
end I3
