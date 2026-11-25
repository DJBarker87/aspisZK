import CompilerRowPoseidonLane25
import I3LinearsReadback
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem baseConst_eval25 (T : Array U32 16#usize) (i : Nat) (x : QM31Exact) :
    (baseConstantsPolynomial T i).eval x = (((T[i]!).val : Nat) : QM31Exact) := by
  unfold baseConstantsPolynomial
  rw [Polynomial.eval_C, baseToQ_word]

/-- Branch 0 (local row 0): the leading pair. The next row of the writer's permutation block equals
`leadPair25` of the row and the absorb row; this is the verifier's `leadingPairPackedPolynomial`. -/
theorem leading_branch25 (p px : Nat → Polynomial QM31Exact) (N X : Nat → Nat) (x : QM31Exact)
    (hp : ∀ i, i < 16 → (p i).eval x = (N i : QM31Exact))
    (hx : ∀ i, i < 16 → (px i).eval x = (X i : QM31Exact)) (g : Nat) (hg : g < 4) :
    (leadingPairPackedPolynomial p px g).eval x =
      towerPack4
        ((I2.leadPair25 N X (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!))
          (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) (4 * g) : Nat) : QM31Exact)
        ((I2.leadPair25 N X (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!))
          (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) (4 * g + 1) : Nat) : QM31Exact)
        ((I2.leadPair25 N X (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!))
          (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) (4 * g + 2) : Nat) : QM31Exact)
        ((I2.leadPair25 N X (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!))
          (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) (4 * g + 3) : Nat) : QM31Exact) := by
  unfold leadingPairPackedPolynomial leadingExternalPolynomial
  rw [← I2.external_initial_agree25]
  have hLA : ∀ m, m < 16 → (leadingAbsorptionPolynomial p px m).eval x = (I2.absIn25 N X m : QM31Exact) := by
    intro m hm
    unfold leadingAbsorptionPolynomial I2.absIn25
    by_cases h8 : m < 8
    · rw [if_pos h8, if_pos h8, Polynomial.eval_add, hp m hm, hx m hm]
      unfold I2.pM25
      rw [natcast_mod25 charp25_qm31]
      push_cast
      rfl
    · rw [if_neg h8, if_neg h8, hp m hm]
  have hE := ex_eval25 _ _ x hLA
  have hC0 : ∀ i, i < 16 →
      (baseConstantsPolynomial aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]! i).eval x =
        ((I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!) i : Nat) : QM31Exact) :=
    fun i _ => baseConst_eval25 _ i x
  have hC1 : ∀ i, i < 16 →
      (baseConstantsPolynomial aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]! i).eval x =
        ((I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!) i : Nat) : QM31Exact) :=
    fun i _ => baseConst_eval25 _ i x
  have hF := fr_eval25 _ _ _ _ x hE hC0
  exact pk_eval25 _ _ _ _ x hF hC1 g hg

/-- A packed pair of full rounds with constants whose lanes evaluate to given naturals. -/
theorem full_pair_gen25 (P Ce Co : Nat → Polynomial QM31Exact) (N ce co : Nat → Nat) (x : QM31Exact)
    (hp : ∀ i, i < 16 → (P i).eval x = (N i : QM31Exact))
    (hCe : ∀ i, i < 16 → (Ce i).eval x = (ce i : QM31Exact))
    (hCo : ∀ i, i < 16 → (Co i).eval x = (co i : QM31Exact)) (g : Nat) (hg : g < 4) :
    (fullRoundPackedPolynomial (fullRoundPolynomial P Ce) Co g).eval x =
      towerPack4 ((I2.fullRound25 (I2.fullRound25 N ce) co (4 * g) : Nat) : QM31Exact)
        ((I2.fullRound25 (I2.fullRound25 N ce) co (4 * g + 1) : Nat) : QM31Exact)
        ((I2.fullRound25 (I2.fullRound25 N ce) co (4 * g + 2) : Nat) : QM31Exact)
        ((I2.fullRound25 (I2.fullRound25 N ce) co (4 * g + 3) : Nat) : QM31Exact) :=
  pk_eval25 _ _ _ _ x (fun j hj => fr_eval25 P Ce N ce x hp hCe j hj) hCo g hg

end I3
