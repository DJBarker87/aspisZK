import CompilerRowPoseidonBranch25
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem rpair1_25 (N : Nat → Nat) (i : Nat) :
    I2.rpair25 N 1 i = I2.fullRound25 (I2.fullRound25 N (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[2]!)))
      (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[3]!)) i := by
  unfold I2.rpair25 I2.applyRound25
  norm_num

theorem rpair9_25 (N : Nat → Nat) (i : Nat) :
    I2.rpair25 N 9 i = I2.fullRound25 (I2.fullRound25 N (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_FINAL[0]!)))
      (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_FINAL[1]!)) i := by
  unfold I2.rpair25 I2.applyRound25
  norm_num

theorem rpair10_25 (N : Nat → Nat) (i : Nat) :
    I2.rpair25 N 10 i = I2.fullRound25 (I2.fullRound25 N (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_FINAL[2]!)))
      (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_FINAL[3]!)) i := by
  unfold I2.rpair25 I2.applyRound25
  norm_num

theorem three_eval25 (low : Nat → Polynomial QM31Exact) (x : QM31Exact) (t : Nat)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0) (u v w : M31Exact) :
    (threeConstantPolynomial (low 1) (low 9) (low 10) u v w).eval x =
      (if 1 = t then 1 else 0) * baseToQ u + (if 9 = t then 1 else 0) * baseToQ v +
        (if 10 = t then 1 else 0) * baseToQ w := by
  unfold threeConstantPolynomial
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hl 1 (by omega),
    hl 9 (by omega), hl 10 (by omega)]

/-- Branches 1: the packed pair of full rounds at local rows 1, 9, 10 (rounds 2-3, 18-19, 20-21). -/
theorem full_branch25 (p low : Nat → Polynomial QM31Exact) (N : Nat → Nat) (x : QM31Exact) (t : Nat)
    (ht : t = 1 ∨ t = 9 ∨ t = 10)
    (hp : ∀ i, i < 16 → (p i).eval x = (N i : QM31Exact))
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0) (g : Nat) (hg : g < 4) :
    (interpolatedFullPackedPolynomial p low g).eval x =
      towerPack4 ((I2.rpair25 N t (4 * g) : Nat) : QM31Exact) ((I2.rpair25 N t (4 * g + 1) : Nat) : QM31Exact)
        ((I2.rpair25 N t (4 * g + 2) : Nat) : QM31Exact) ((I2.rpair25 N t (4 * g + 3) : Nat) : QM31Exact) := by
  unfold interpolatedFullPackedPolynomial evenFullConstantPolynomial oddFullConstantPolynomial
    interpolatedColumnPolynomial
  rw [← I2.external_initial_agree25, ← I2.external_final_agree25]
  rcases ht with rfl | rfl | rfl
  · simp only [rpair1_25]
    refine full_pair_gen25 _ _ _ N _ _ x hp ?_ ?_ g hg
    · intro i hi
      rw [three_eval25 low x 1 hl]
      simp [baseToQ_word, I2.st25]
    · intro i hi
      rw [three_eval25 low x 1 hl]
      simp [baseToQ_word, I2.st25]
  · simp only [rpair9_25]
    refine full_pair_gen25 _ _ _ N _ _ x hp ?_ ?_ g hg
    · intro i hi
      rw [three_eval25 low x 9 hl]
      simp [baseToQ_word, I2.st25]
    · intro i hi
      rw [three_eval25 low x 9 hl]
      simp [baseToQ_word, I2.st25]
  · simp only [rpair10_25]
    refine full_pair_gen25 _ _ _ N _ _ x hp ?_ ?_ g hg
    · intro i hi
      rw [three_eval25 low x 10 hl]
      simp [baseToQ_word, I2.st25]
    · intro i hi
      rw [three_eval25 low x 10 hl]
      simp [baseToQ_word, I2.st25]

end I3
