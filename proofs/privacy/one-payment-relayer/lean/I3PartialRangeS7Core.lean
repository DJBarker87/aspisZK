import I3ValueRangeModel

/-! The literal thirty partial-bit operands and thirty-one residual polynomials.
Degree facts are generic; no concrete terminal or writer attachment is assumed. -/
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators

def partialBitPolynomial (z succ xor : Nat → Polynomial QM31Exact) (bit : Nat) :=
  if bit<10 then z (3+bit)
  else if bit<24 then succ (2+bit-10) else xor (10+bit-24)

def partialRangePolynomial (z succ xor : Nat → Polynomial QM31Exact) (j : Nat) :=
  if j<30 then (partialBitPolynomial z succ xor j)^2-partialBitPolynomial z succ xor j
  else if j=30 then z 2-∑ b : Fin 30, Polynomial.C (2^b.val)*partialBitPolynomial z succ xor b.val
  else 0

theorem partialBitPolynomial_degree (z succ xor : Nat → Polynomial QM31Exact)
    (hz : ∀ j, (z j).natDegree ≤ 1) (hs : ∀ j, (succ j).natDegree ≤ 10)
    (hx : ∀ j, (xor j).natDegree ≤ 1) (j : Nat) :
    (partialBitPolynomial z succ xor j).natDegree ≤ 10 := by
  unfold partialBitPolynomial
  split_ifs
  · exact (hz _).trans (by decide)
  · exact hs _
  · exact (hx _).trans (by decide)

theorem partialRangePolynomial_degree (z succ xor : Nat → Polynomial QM31Exact)
    (hz : ∀ j, (z j).natDegree ≤ 1) (hs : ∀ j, (succ j).natDegree ≤ 10)
    (hx : ∀ j, (xor j).natDegree ≤ 1) (j : Nat) :
    (partialRangePolynomial z succ xor j).natDegree ≤ 20 := by
  have hb := partialBitPolynomial_degree z succ xor hz hs hx
  unfold partialRangePolynomial
  split_ifs
  · apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · rw [pow_two]
      exact Polynomial.natDegree_mul_le.trans (by have := hb j; omega)
    · exact (hb j).trans (by decide)
  · have sumDegree : (∑ b : Fin 30, Polynomial.C (2^b.val)*partialBitPolynomial z succ xor b.val).natDegree ≤ 10 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro b _
      exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,Nat.zero_add] using hb b.val)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((hz 2).trans (by decide)) (sumDegree.trans (by decide)))
  · simp

#print axioms partialBitPolynomial_degree
#print axioms partialRangePolynomial_degree
end I3
