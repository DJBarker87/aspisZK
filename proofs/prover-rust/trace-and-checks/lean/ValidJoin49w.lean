import ValidJoin49v
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
/-- Branch-local field lifts: unused openings are arbitrary field values.
ADDED hp/hs/hx are local evaluation equations, required only under their gates. -/
theorem projected_branch_zero49 (p ps px low : Nat → Polynomial QM31Exact) (block : Polynomial QM31Exact)
    (x : QM31Exact) (N M X : Nat → Nat) (t : Nat) (ht : t < 16)
    (hp : t ≤ 10 → ∀ i, i < 16 → (p i).eval x = (N i : QM31Exact))
    (hs : t ≤ 10 → ∀ i, i < 16 → (ps i).eval x = (M i : QM31Exact))
    (hx : t = 0 → ∀ i, i < 16 → (px i).eval x = (X i : QM31Exact))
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
  have hpack (ht10 : t ≤ 10) : (towerPackPolynomial ps (4 * g)).eval x =
      towerPack4 ((M (4 * g) : Nat) : QM31Exact) ((M (4 * g + 1) : Nat) : QM31Exact)
        ((M (4 * g + 2) : Nat) : QM31Exact) ((M (4 * g + 3) : Nat) : QM31Exact) := by
    rw [towerPackPolynomial_eval, hs ht10 _ (by omega), hs ht10 _ (by omega), hs ht10 _ (by omega), hs ht10 _ (by omega)]
  unfold projectedPoseidonPolynomial preparedProductsPolynomial
  rw [Polynomial.eval_mul, hsm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_sub,
    hw.1, hw.2.1, hw.2.2]
  by_cases ha : t = 0
  · have b0 : (poseidonPredictedPolynomial p px low g 0).eval x =
        towerPack4 ((M (4 * g) : Nat) : QM31Exact) ((M (4 * g + 1) : Nat) : QM31Exact)
          ((M (4 * g + 2) : Nat) : QM31Exact) ((M (4 * g + 3) : Nat) : QM31Exact) := by
      show (leadingPairPackedPolynomial p px g).eval x = _
      rw [leading_branch25 p px N X x (hp (by omega)) (hx ha) g hg, hrow0 ha _ (by omega), hrow0 ha _ (by omega),
        hrow0 ha _ (by omega), hrow0 ha _ (by omega)]
    rw [hpack (by omega), b0, if_pos ha, if_neg (by omega), if_neg (by omega)]
    simp
  · by_cases hb : t = 1 ∨ t = 9 ∨ t = 10
    · have b1 : (poseidonPredictedPolynomial p px low g 1).eval x =
          towerPack4 ((M (4 * g) : Nat) : QM31Exact) ((M (4 * g + 1) : Nat) : QM31Exact)
            ((M (4 * g + 2) : Nat) : QM31Exact) ((M (4 * g + 3) : Nat) : QM31Exact) := by
        show (interpolatedFullPackedPolynomial p low g).eval x = _
        rw [full_branch25 p low N x t hb (hp (by omega)) hl g hg, hrow (by omega) (by omega) _ (by omega),
          hrow (by omega) (by omega) _ (by omega), hrow (by omega) (by omega) _ (by omega),
          hrow (by omega) (by omega) _ (by omega)]
      rw [hpack (by omega), b1, if_neg ha, if_pos hb, if_neg (by omega)]
      simp
    · by_cases hc : 2 ≤ t ∧ t ≤ 8
      · have b2 : (poseidonPredictedPolynomial p px low g 2).eval x =
            towerPack4 ((M (4 * g) : Nat) : QM31Exact) ((M (4 * g + 1) : Nat) : QM31Exact)
              ((M (4 * g + 2) : Nat) : QM31Exact) ((M (4 * g + 3) : Nat) : QM31Exact) := by
          show (towerPackPolynomial (internalRoundPolynomial (internalRoundPolynomial p (internalConstantPolynomial low 0))
            (internalConstantPolynomial low 1)) (4 * g)).eval x = _
          rw [internal_branch25 p low N x t hc.1 hc.2 (hp (by omega)) hl g hg, hrow (by omega) (by omega) _ (by omega),
            hrow (by omega) (by omega) _ (by omega), hrow (by omega) (by omega) _ (by omega),
            hrow (by omega) (by omega) _ (by omega)]
        rw [hpack (by omega), b2, if_neg ha, if_neg hb, if_pos hc]
        simp
      · rw [if_neg ha, if_neg hb, if_neg hc]
        simp

#print axioms projected_branch_zero49
end I3
