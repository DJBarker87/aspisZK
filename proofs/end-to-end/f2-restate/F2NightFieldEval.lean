import F2NightIndexedPower

/-! Meter the products and sums of the raw coefficient fold. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly

private def fieldEvalStep {S : Type} [Semiring S] (x : S)
    (acc : S × (Nat × Nat)) (a : S × Nat) : S × (Nat × Nat) :=
  let power := indexedPowerLoop 1 x a.2
  (acc.1 + a.1 * power.1, acc.2.1 + power.2 + 1, acc.2.2 + 1)

/-- Result, products (including squares), and additions of the coefficient fold. -/
def fieldEval {S : Type} [Semiring S] (x : S) (p : CPolynomial.Raw S) :
    S × (Nat × Nat) :=
  p.zipIdx.foldl (fieldEvalStep x) (0, 0, 0)

private theorem fieldEvalList_value {S : Type} [Semiring S] (x : S)
    (xs : List S) (i : Nat) (acc : S × (Nat × Nat)) :
    ((xs.zipIdx i).foldl (fieldEvalStep x) acc).1 =
      (xs.zipIdx i).foldl (fun v (a, j) => v + a * x ^ j) acc.1 := by
  induction xs generalizing i acc with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, ih, fieldEvalStep,
      indexedPowerLoop_value, one_mul]

theorem fieldEval_value {S : Type} [Semiring S] (x : S) (p : CPolynomial.Raw S) :
    (fieldEval x p).1 = p.eval₂ (RingHom.id S) x := by
  simp only [fieldEval, CPolynomial.Raw.eval₂, Array.foldl_zipIdx_eq_foldl_toList_zipIdx,
    fieldEvalList_value, RingHom.id_apply]

private theorem fieldEvalList_additions {S : Type} [Semiring S] (x : S)
    (xs : List S) (i : Nat) (acc : S × (Nat × Nat)) :
    ((xs.zipIdx i).foldl (fieldEvalStep x) acc).2.2 = acc.2.2 + xs.length := by
  induction xs generalizing i acc with
  | nil => simp
  | cons a xs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, ih, fieldEvalStep, List.length_cons]
    omega

theorem fieldEval_additions {S : Type} [Semiring S] (x : S) (p : CPolynomial.Raw S) :
    (fieldEval x p).2.2 = p.size := by
  simp only [fieldEval, Array.foldl_zipIdx_eq_foldl_toList_zipIdx, fieldEvalList_additions,
    Nat.zero_add, Array.length_toList]

private theorem fieldEvalList_products {S : Type} [Semiring S] (x : S)
    (xs : List S) (i : Nat) (acc : S × (Nat × Nat)) (hi : i + xs.length ≤ 1025) :
    ((xs.zipIdx i).foldl (fieldEvalStep x) acc).2.1 ≤ acc.2.1 + 21 * xs.length := by
  induction xs generalizing i acc with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons] at hi
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
    refine (ih (i + 1) (fieldEvalStep x acc (a, i)) (by omega)).trans ?_
    have hpow := indexedPowerLoop_cost_le (1 : S) x i (by omega)
    dsimp only [fieldEvalStep]
    omega

theorem fieldEval_products {S : Type} [Semiring S] (x : S) (p : CPolynomial.Raw S)
    (hp : p.size ≤ 1025) : (fieldEval x p).2.1 ≤ 21 * p.size := by
  simp only [fieldEval, Array.foldl_zipIdx_eq_foldl_toList_zipIdx]
  simpa only [Nat.zero_add, Array.length_toList] using
    fieldEvalList_products x p.toList 0 (0, 0, 0)
      (by simpa only [Nat.zero_add, Array.length_toList] using hp)

theorem fieldEval_exact {S : Type} [Semiring S] (x : S) (p : CPolynomial.Raw S) :
    ((fieldEval x p).1, (fieldEval x p).2.2) = evalFoldSteps (RingHom.id S) x p := by
  rw [fieldEval_value, fieldEval_additions, evalFoldSteps_exact]

theorem fieldEval_nonempty :
    let p : CPolynomial.Raw Nat := #[2, 0, 1]
    ((fieldEval 3 p).1, (fieldEval 3 p).2.2) = (11, 3) := by
  exact (fieldEval_exact 3 #[2, 0, 1]).trans evalFoldSteps_retains_raw_zero

#print axioms fieldEval_value
#print axioms fieldEval_additions
#print axioms fieldEval_products
#print axioms fieldEval_exact
#print axioms fieldEval_nonempty

end AspisE2E.F2Night
