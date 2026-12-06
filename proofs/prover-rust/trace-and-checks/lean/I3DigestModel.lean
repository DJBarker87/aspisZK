import I3ArrayPolynomialUpdate
import I3LiftM31
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def digestExpectedField (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool) (j : Nat) :=
  baseToQ (if tweak ∧ j+1=8 then absM31 expected[j]!+absM31 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK else absM31 expected[j]!)

def digestPrefixPolynomial (old p : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact)
    (start : Nat) (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool) : Nat → Nat → Polynomial QM31Exact
  | 0 => old
  | k+1 => updatePolynomial (digestPrefixPolynomial old p s start expected tweak k) k
      (old k+s*(p (start+k)-C (digestExpectedField expected tweak k)))

theorem digestPrefixPolynomial_succ (old p : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact)
    (start : Nat) (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool) (k : Nat) :
    digestPrefixPolynomial old p s start expected tweak (k+1)=
      updatePolynomial (digestPrefixPolynomial old p s start expected tweak k) k
        (old k+s*(p (start+k)-C (digestExpectedField expected tweak k))) := rfl

theorem digestPrefixPolynomial_frame (old p : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact)
    (start : Nat) (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool) (n j : Nat) (hj : n ≤ j) :
    digestPrefixPolynomial old p s start expected tweak n j=old j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digestPrefixPolynomial_succ,updatePolynomial,if_neg (by omega)]
    exact ih (by omega)

theorem digestPrefixPolynomial_degree (old p : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact)
    (start : Nat) (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool)
    (ho : ∀ j, (old j).natDegree ≤ 3) (hp : ∀ j, (p j).natDegree ≤ 1) (hs : s.natDegree ≤ 2) (n j : Nat) :
    (digestPrefixPolynomial old p s start expected tweak n j).natDegree ≤ 3 := by
  induction n with
  | zero => exact ho j
  | succ n ih =>
    rw [digestPrefixPolynomial_succ]
    apply updatePolynomial_degree _ _ _ j 3 ih
    have hd : (p (start+n)-C (digestExpectedField expected tweak n)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp only [Polynomial.natDegree_C]; have := hp (start+n); omega)
    have hm : (s*(p (start+n)-C (digestExpectedField expected tweak n))).natDegree ≤ 3 :=
      Polynomial.natDegree_mul_le.trans (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (ho n) hm)

#print axioms digestPrefixPolynomial_frame
#print axioms digestPrefixPolynomial_degree
end I3
