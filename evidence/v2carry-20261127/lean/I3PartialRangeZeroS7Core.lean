import I3PartialRangeS7Core

/-! The pure Boolean/reconstruction facts needed by the literal partial block.
The actual writer and source readback must still supply these hypotheses. -/
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators

theorem partial_boolean_eval_zeroS7 (p : Polynomial QM31Exact) (x : QM31Exact)
    (h : p.eval x*p.eval x-p.eval x=0) : (p^2-p).eval x=0 := by
  simpa only [Polynomial.eval_sub,Polynomial.eval_pow,pow_two,Polynomial.eval_mul] using h

theorem partial_reconstruction_evalS7 (z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact) :
    (∑ b : Fin 30, C (2^b.val)*partialBitPolynomial z succ xor b.val).eval x =
      ∑ b : Fin 30, (2^b.val : QM31Exact)*(partialBitPolynomial z succ xor b.val).eval x := by
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]

theorem partialRangePolynomial_zero (z succ xor : Nat → Polynomial QM31Exact)
    (x : QM31Exact)
    (hbool : ∀ b : Fin 30,
      (partialBitPolynomial z succ xor b.val).eval x *
        (partialBitPolynomial z succ xor b.val).eval x -
        (partialBitPolynomial z succ xor b.val).eval x = 0)
    (hreconstruction : (z 2).eval x = ∑ b : Fin 30,
      (2^b.val : QM31Exact) * (partialBitPolynomial z succ xor b.val).eval x)
    (j : Nat) : (partialRangePolynomial z succ xor j).eval x = 0 := by
  unfold partialRangePolynomial
  by_cases hj : j < 30
  · rw [if_pos hj]
    exact partial_boolean_eval_zeroS7 _ x (hbool ⟨j,hj⟩)
  · rw [if_neg hj]
    split_ifs
    · rw [Polynomial.eval_sub,partial_reconstruction_evalS7,hreconstruction,sub_self]
    · simp

#print axioms partial_boolean_eval_zeroS7
#print axioms partial_reconstruction_evalS7
#print axioms partialRangePolynomial_zero
end I3
