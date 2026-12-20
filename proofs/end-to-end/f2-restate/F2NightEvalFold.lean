import CompPoly.Univariate.ToPoly.Impl

/-! Meter the existing indexed coefficient fold, preserving its accumulation order. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly

def evalFoldSteps {R S : Type} [Semiring R] [Semiring S]
    (f : R →+* S) (x : S) (p : CPolynomial.Raw R) : S × Nat :=
  p.zipIdx.foldl (fun acc (a, i) => (acc.1 + f a * x ^ i, acc.2 + 1)) (0, 0)

private theorem evalFold_list {R S : Type} [Semiring R] [Semiring S]
    (f : R →+* S) (x : S) (xs : List (R × Nat)) (v : S) (n : Nat) :
    xs.foldl (fun acc (a, i) => (acc.1 + f a * x ^ i, acc.2 + 1)) (v, n) =
      (xs.foldl (fun acc (a, i) => acc + f a * x ^ i) v, n + xs.length) := by
  induction xs generalizing v n with
  | nil => simp
  | cons a xs ih =>
    rcases a with ⟨a, i⟩
    simp only [List.foldl_cons, ih, List.length_cons]
    congr 1
    omega

theorem evalFoldSteps_exact {R S : Type} [Semiring R] [Semiring S]
    (f : R →+* S) (x : S) (p : CPolynomial.Raw R) :
    evalFoldSteps f x p = (p.eval₂ f x, p.size) := by
  simp only [evalFoldSteps, CPolynomial.Raw.eval₂, Array.foldl_zipIdx_eq_foldl_toList_zipIdx,
    evalFold_list, Nat.zero_add, List.length_zipIdx, Array.length_toList]

theorem evalFoldSteps_empty :
    evalFoldSteps (RingHom.id Nat) 3 (#[] : CPolynomial.Raw Nat) = (0, 0) := rfl

theorem evalFoldSteps_retains_raw_zero :
    evalFoldSteps (RingHom.id Nat) 3 (#[2, 0, 1] : CPolynomial.Raw Nat) = (11, 3) := rfl

#print axioms evalFoldSteps_exact
#print axioms evalFoldSteps_empty
#print axioms evalFoldSteps_retains_raw_zero

end AspisE2E.F2Night
