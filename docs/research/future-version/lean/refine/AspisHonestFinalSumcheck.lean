import AspisFinalSumcheckModel
import Mathlib.Algebra.Polynomial.Degree.Support

/-! Causal forward binary sumcheck messages in the model's (c0,c2) format.
The verifier derives c1 from the independently computed true initial sum.
The proof is symbolic in the round count and vector functions. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFinalSumcheck
open AspisFuture.StageD Polynomial Finset
open scoped BigOperators
variable {K E : Type} [Field K] [Field E]
attribute [local instance] Classical.propDecidable

theorem quadratic_reconstruct (p : E[X]) (hp : p.natDegree ≤ 2) :
    proverPoly (p.eval 0 + p.eval 1) (p.coeff 0) (p.coeff 2) = p := by
  have h : p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X^2 := by
    have hh := p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree < 3)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
      mul_one, zero_add, pow_one] using hh
  have he0 := congrArg (fun q : E[X] => q.eval 0) h
  have he1 := congrArg (fun q : E[X] => q.eval 1) h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : 2 ≠ 0),
    one_pow, mul_zero, mul_one, add_zero] at he0 he1
  unfold proverPoly
  rw [he0, he1]
  rw [show p.coeff 0 + (p.coeff 0 + p.coeff 1 + p.coeff 2) - p.coeff 0 -
    p.coeff 0 - p.coeff 2 = p.coeff 1 by ring]
  calc
    C (p.coeff 2) * X^2 + C (p.coeff 1) * X + C (p.coeff 0) =
      C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X^2 := by ring
    _ = p := h.symm

def rounds (iota : K →+* E) : List K → (Nat → E) → (Nat → E) → List (K × E × E)
  | [], _, _ => []
  | r :: rs, f, u =>
    let p := roundPoly (2^rs.length) f u
    (r, p.coeff 0, p.coeff 2) :: rounds iota rs (fold (iota r) f) (fold (iota r) u)

theorem rounds_length (iota : K →+* E) (rs : List K) (f u : Nat → E) :
    (rounds iota rs f u).length = rs.length := by
  induction rs generalizing f u with
  | nil => rfl
  | cons r rs ih => exact congrArg Nat.succ (ih _ _)

theorem challenges_read (iota : K →+* E) (rs : List K) (f u : Nat → E) :
    (rounds iota rs f u).map Prod.fst = rs := by
  induction rs generalizing f u with
  | nil => rfl
  | cons r rs ih => exact congrArg (List.cons r) (ih _ _)

theorem honest_final (iota : K →+* E) (rs : List K) (f u : Nat → E) :
    finalClaim iota (rounds iota rs f u)
      (∑ j ∈ range (2^rs.length), f j * u j) =
      foldAll iota rs f 0 * foldAll iota rs u 0 := by
  induction rs generalizing f u with
  | nil => simp only [rounds, finalClaim, List.length_nil, pow_zero,
      Finset.sum_range_one, foldAll]
  | cons r rs ih =>
    have hs := roundPoly_sum (2^rs.length) f u
    have hp := quadratic_reconstruct (roundPoly (2^rs.length) f u)
      (roundPoly_natDegree_le _ _ _)
    have he := congrArg (fun p : E[X] => p.eval (iota r)) hp
    rw [hs, roundPoly_eval] at he
    change finalClaim iota (rounds iota rs (fold (iota r) f) (fold (iota r) u))
      ((proverPoly (∑ j ∈ range (2^(rs.length+1)), f j*u j)
        ((roundPoly (2^rs.length) f u).coeff 0)
        ((roundPoly (2^rs.length) f u).coeff 2)).eval (iota r)) = _
    rw [show 2^(rs.length+1) = 2 * 2^rs.length by rw [pow_succ'], he]
    exact ih _ _

#print axioms quadratic_reconstruct
#print axioms rounds_length
#print axioms challenges_read
#print axioms honest_final
end AspisRefine.HonestFinalSumcheck
