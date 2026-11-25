import CompilerRowPoseidonBranch3_25
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem lw_eval25 (low : Nat → Polynomial QM31Exact) (x : QM31Exact) (t : Nat) (ht : t < 16)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0) :
    (poseidonLowWeights low 0).eval x = (if t = 0 then 1 else 0) ∧
    (poseidonLowWeights low 1).eval x = (if t = 1 ∨ t = 9 ∨ t = 10 then 1 else 0) ∧
    (poseidonLowWeights low 2).eval x = (if 2 ≤ t ∧ t ≤ 8 then 1 else 0) := by
  have hs : ∀ (f : Nat → Polynomial QM31Exact) (n : Nat),
      (∑ k ∈ Finset.range n, f k).eval x = ∑ k ∈ Finset.range n, (f k).eval x := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih]
  have h7 := hs (fun j => low (j + 2)) 7
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨
      t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [poseidonLowWeights, hl, h7, Finset.sum_range_succ, Polynomial.eval_add]

/-- The packed Poseidon summand vanishes at a Boolean row. Hypotheses are about the evaluations of the
lane polynomials at that row: `p` lanes are the row's cells (`N`), `ps` lanes the next row's cells (`M`),
`px` lanes the row `r xor 12` cells (`X`), `low` the one-hot local-row selector, and the witness relation
`hrow` between the next row and the current rows (local row 0: the leading pair; local rows 1..10: the
round pair of that row; local rows 11..15 carry no constraint). -/
theorem projected_zero25 (p ps px low : Nat → Polynomial QM31Exact) (block : Polynomial QM31Exact)
    (x : QM31Exact) (N M X : Nat → Nat) (t : Nat) (ht : t < 16)
    (hp : ∀ i, i < 16 → (p i).eval x = (N i : QM31Exact))
    (hs : ∀ i, i < 16 → (ps i).eval x = (M i : QM31Exact))
    (hx : ∀ i, i < 16 → (px i).eval x = (X i : QM31Exact))
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (hrow0 : t = 0 → ∀ i, i < 16 → M i = I2.leadPair25 N X
      (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!))
      (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) i)
    (hrow : 1 ≤ t → t ≤ 10 → ∀ i, i < 16 → M i = I2.rpair25 N t i)
    (g : Nat) (hg : g < 4) :
    (projectedPoseidonPolynomial p ps px low block g).eval x = 0 := by
  have hw := lw_eval25 low x t ht hl
  have hsm : ∀ (f : Nat → Polynomial QM31Exact) (n : Nat),
      (∑ k ∈ Finset.range n, f k).eval x = ∑ k ∈ Finset.range n, (f k).eval x := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih]
  have hpack : (towerPackPolynomial ps (4 * g)).eval x =
      towerPack4 ((M (4 * g) : Nat) : QM31Exact) ((M (4 * g + 1) : Nat) : QM31Exact)
        ((M (4 * g + 2) : Nat) : QM31Exact) ((M (4 * g + 3) : Nat) : QM31Exact) := by
    rw [towerPackPolynomial_eval, hs _ (by omega), hs _ (by omega), hs _ (by omega), hs _ (by omega)]
  unfold projectedPoseidonPolynomial preparedProductsPolynomial
  rw [Polynomial.eval_mul, hsm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_sub,
    hw.1, hw.2.1, hw.2.2]
  by_cases ha : t = 0
  · have b0 : (poseidonPredictedPolynomial p px low g 0).eval x =
        towerPack4 ((M (4 * g) : Nat) : QM31Exact) ((M (4 * g + 1) : Nat) : QM31Exact)
          ((M (4 * g + 2) : Nat) : QM31Exact) ((M (4 * g + 3) : Nat) : QM31Exact) := by
      show (leadingPairPackedPolynomial p px g).eval x = _
      rw [leading_branch25 p px N X x hp hx g hg, hrow0 ha _ (by omega), hrow0 ha _ (by omega),
        hrow0 ha _ (by omega), hrow0 ha _ (by omega)]
    rw [hpack, b0, if_pos ha, if_neg (by omega), if_neg (by omega)]
    simp
  · by_cases hb : t = 1 ∨ t = 9 ∨ t = 10
    · have b1 : (poseidonPredictedPolynomial p px low g 1).eval x =
          towerPack4 ((M (4 * g) : Nat) : QM31Exact) ((M (4 * g + 1) : Nat) : QM31Exact)
            ((M (4 * g + 2) : Nat) : QM31Exact) ((M (4 * g + 3) : Nat) : QM31Exact) := by
        show (interpolatedFullPackedPolynomial p low g).eval x = _
        rw [full_branch25 p low N x t hb hp hl g hg, hrow (by omega) (by omega) _ (by omega),
          hrow (by omega) (by omega) _ (by omega), hrow (by omega) (by omega) _ (by omega),
          hrow (by omega) (by omega) _ (by omega)]
      rw [hpack, b1, if_neg ha, if_pos hb, if_neg (by omega)]
      simp
    · by_cases hc : 2 ≤ t ∧ t ≤ 8
      · have b2 : (poseidonPredictedPolynomial p px low g 2).eval x =
            towerPack4 ((M (4 * g) : Nat) : QM31Exact) ((M (4 * g + 1) : Nat) : QM31Exact)
              ((M (4 * g + 2) : Nat) : QM31Exact) ((M (4 * g + 3) : Nat) : QM31Exact) := by
          show (towerPackPolynomial (internalRoundPolynomial (internalRoundPolynomial p (internalConstantPolynomial low 0))
            (internalConstantPolynomial low 1)) (4 * g)).eval x = _
          rw [internal_branch25 p low N x t hc.1 hc.2 hp hl g hg, hrow (by omega) (by omega) _ (by omega),
            hrow (by omega) (by omega) _ (by omega), hrow (by omega) (by omega) _ (by omega),
            hrow (by omega) (by omega) _ (by omega)]
        rw [hpack, b2, if_neg ha, if_neg hb, if_pos hc]
        simp
      · rw [if_neg ha, if_neg hb, if_neg hc]
        simp

end I3
