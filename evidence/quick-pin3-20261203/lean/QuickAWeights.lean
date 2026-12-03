import SatNativeWeights
import GuardModelSourceWeights

/-! Proves the A-lane weight equality
`∀ lane, PTOP.EarlyRows.aLane lane → PTOP.Satisfier.Native.weights lane = PTOP.GuardModel.sourceAWeights lane`
equating `I3.publicWeight42` (emitted mask weight table) with `GuardModel.sourceAWeights`
on all 12 A-lanes (10 M-lanes `16..25`, G-lane `27`, D-lane `28`).
Minimal imports (`SatNativeWeights`, `GuardModelSourceWeights`) keep RSS low. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open scoped BigOperators

namespace ManySpend.Quick

open AspisV8R15.ExactTowerBase Polynomial
open PTOP.EarlyRows PTOP.GuardModel PTOP.Satisfier
open PTOP.GuardBridgeEarlySplit PTOP.GuardBridgeEarlyMGRound
open PTOP.GuardBridgeEarlyWeightTable PTOP.GuardBridgeEarlyMGTable

attribute [local instance] AspisV8R15.ExactTowerBase.m31PrimeFact AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless

private lemma linearSuffix_10 {K : Type*} [AddCommMonoid K] (v : Nat → K) :
    I3.linearSuffix v 10 = 0 := by
  simp [I3.linearSuffix]

private lemma linearWeighted_10 {K : Type*} [AddCommMonoid K] (v : Nat → K) :
    I3.linearWeighted v 10 = 0 := by
  simp [I3.linearWeighted]

private lemma linearForm_eval_eq (a b : QM31Exact) (point : List QM31Exact) :
    (I3.linearFormPolynomial a b (fun i => C (point.getD i 0))).eval 0 =
      ∑ i : Fin 10, (a + b * (i.val : QM31Exact)) * point.getD i.val 0 := by
  let v : Nat → QM31Exact := fun i => point.getD i 0
  have hev : (I3.linearFormPolynomial a b (fun i => C (v i))).eval 0 =
      a * I3.linearSuffix v 0 + b * I3.linearWeighted v 0 := by
    simp only [I3.linearFormPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, I3.linearSuffix_eval, I3.linearWeighted_eval]
  rw [hev]
  have hs0 : I3.linearSuffix v 0 = v 0 + (v 1 + (v 2 + (v 3 + (v 4 + (v 5 + (v 6 + (v 7 + (v 8 + (v 9 + 0))))))))) := by
    rw [I3.linearSuffix_step v 0 (by omega), I3.linearSuffix_step v 1 (by omega),
        I3.linearSuffix_step v 2 (by omega), I3.linearSuffix_step v 3 (by omega),
        I3.linearSuffix_step v 4 (by omega), I3.linearSuffix_step v 5 (by omega),
        I3.linearSuffix_step v 6 (by omega), I3.linearSuffix_step v 7 (by omega),
        I3.linearSuffix_step v 8 (by omega), I3.linearSuffix_step v 9 (by omega),
        linearSuffix_10]
  have hw0 : I3.linearWeighted v 0 =
      (v 1 + (v 2 + (v 3 + (v 4 + (v 5 + (v 6 + (v 7 + (v 8 + (v 9 + 0))))))))) +
      ((v 2 + (v 3 + (v 4 + (v 5 + (v 6 + (v 7 + (v 8 + (v 9 + 0)))))))) +
      ((v 3 + (v 4 + (v 5 + (v 6 + (v 7 + (v 8 + (v 9 + 0))))))) +
      ((v 4 + (v 5 + (v 6 + (v 7 + (v 8 + (v 9 + 0)))))) +
      ((v 5 + (v 6 + (v 7 + (v 8 + (v 9 + 0))))) +
      ((v 6 + (v 7 + (v 8 + (v 9 + 0)))) +
      ((v 7 + (v 8 + (v 9 + 0))) +
      ((v 8 + (v 9 + 0)) +
      ((v 9 + 0) + 0)))))))) := by
    rw [I3.linearWeighted_zero,
        I3.linearWeighted_step v 1 (by omega) (by omega),
        I3.linearWeighted_step v 2 (by omega) (by omega),
        I3.linearWeighted_step v 3 (by omega) (by omega),
        I3.linearWeighted_step v 4 (by omega) (by omega),
        I3.linearWeighted_step v 5 (by omega) (by omega),
        I3.linearWeighted_step v 6 (by omega) (by omega),
        I3.linearWeighted_step v 7 (by omega) (by omega),
        I3.linearWeighted_step v 8 (by omega) (by omega),
        I3.linearWeighted_step v 9 (by omega) (by omega),
        linearWeighted_10,
        I3.linearSuffix_step v 1 (by omega), I3.linearSuffix_step v 2 (by omega),
        I3.linearSuffix_step v 3 (by omega), I3.linearSuffix_step v 4 (by omega),
        I3.linearSuffix_step v 5 (by omega), I3.linearSuffix_step v 6 (by omega),
        I3.linearSuffix_step v 7 (by omega), I3.linearSuffix_step v 8 (by omega),
        I3.linearSuffix_step v 9 (by omega), linearSuffix_10]
  rw [hs0, hw0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  dsimp only [v]
  ring

private lemma linearForm_shared_eq (point : List QM31Exact) :
    (I3.linearFormPolynomial 3 22 (fun i => C (point.getD i 0))).eval 0 =
      linearForm (sourceScalar 0) point := by
  rw [linearForm_eval_eq 3 22 point]
  unfold linearForm
  apply Finset.sum_congr rfl
  intro i _
  rw [sourceScalar_shared]

private lemma linearForm_explicit_eq (point : List QM31Exact) :
    (I3.linearFormPolynomial 275 150 (fun i => C (point.getD i 0))).eval 0 =
      linearForm (sourceScalar 16) point := by
  rw [linearForm_eval_eq 275 150 point]
  unfold linearForm
  apply Finset.sum_congr rfl
  intro i _
  rw [sourceScalar_explicit]

private lemma maskExponent_true_eq_mExponent (m : Fin 10) :
    I3.maskExponent true m.val = mExponent m := by
  fin_cases m <;> decide +kernel

private lemma mExponent_inj : ∀ a b : Fin 10, mExponent a = mExponent b → a = b := by
  decide

private lemma maskExponent_true_inj (i : Nat) (hi : i < 10) (m : Fin 10)
    (heq : I3.maskExponent true i = I3.maskExponent true m.val) : i = m.val := by
  have hm : mExponent ⟨i, hi⟩ = mExponent m := by
    rw [← maskExponent_true_eq_mExponent ⟨i, hi⟩, ← maskExponent_true_eq_mExponent m]
    exact heq
  exact congrArg Fin.val (mExponent_inj ⟨i, hi⟩ m hm)

private lemma towerBasis_eq_mTower (m : Fin 10) :
    I3.towerBasis (m.val % 4) = mTower PTOP.GuardModel.tower m := by
  fin_cases m <;> rfl

private lemma writerStage_zero_all {K : Type*} [Zero K] (exp : Nat → Nat) (k j : Nat) :
    I3.writerStage (fun _ => (0 : K)) (fun _ => 0) exp k j = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [I3.writerStage]
    split_ifs
    · rfl
    · exact ih

private lemma writerStage_congr_full {K : Type*} (init1 init2 val1 val2 : Nat → K) (exp : Nat → Nat)
    (hinit : ∀ j, init1 j = init2 j) (k : Nat) (hval : ∀ i < k, val1 i = val2 i) (j : Nat) :
    I3.writerStage init1 val1 exp k j = I3.writerStage init2 val2 exp k j := by
  induction k with
  | zero => exact hinit j
  | succ k ih =>
    simp only [I3.writerStage]
    split_ifs
    · exact hval k (Nat.lt_succ_self k)
    · exact ih (fun i hi => hval i (Nat.lt_succ_of_lt hi))

private lemma writerStage_single {K : Type*} [Zero K] (exp : Nat → Nat) (m : Nat) (c : K)
    (hinj : ∀ i < 10, exp i = exp m → i = m) :
    ∀ k ≤ 10, ∀ j,
      I3.writerStage (fun _ => (0 : K)) (fun i => if i = m then c else 0) exp k j =
        if m < k ∧ j = exp m then c else 0 := by
  intro k hk
  induction k with
  | zero =>
    intro j
    simp [I3.writerStage]
  | succ k ih =>
    intro j
    simp only [I3.writerStage]
    by_cases hje : j = exp k
    · simp only [hje, ↓reduceIte]
      by_cases hkm : k = m
      · subst hkm
        simp only [↓reduceIte, Nat.lt_succ_self, and_self]
      · have hne : exp k ≠ exp m := fun h => hkm (hinj k (by omega) h)
        simp only [hkm, ↓reduceIte, hne, and_false]
    · simp only [hje, ↓reduceIte, ih (by omega) j]
      by_cases hkm : k = m
      · subst hkm
        simp only [hje, and_false, ↓reduceIte]
      · have hlt : (m < k + 1) ↔ (m < k) := by omega
        simp only [hlt]

private lemma publicWeight42_eval_form (l : Fin 29) (point : List QM31Exact) :
    I3.publicWeight42 l point =
      (∑ k : Fin 27,
        I3.maskCoefficients I3.towerBasis
          (fun i => ((Pi.single l (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0)
          (fun i => ((Pi.single l (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 (16 + i))).eval 0)
          k.val *
        ((I3.linearFormPolynomial 3 22 (fun i => C (point.getD i 0))).eval 0) ^ k.val) +
      (1 + ((I3.linearFormPolynomial 275 150 (fun i => C (point.getD i 0))).eval 0) ^ 26) *
        ((Pi.single l (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) 27).eval 0 := by
  unfold I3.publicWeight42
  change (I3.selectedMaskPolynomial
      (fun i => (Pi.single l (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i))
      (fun i => (Pi.single l (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 (16 + i)))
      ((Pi.single l (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) 27)
      (fun i => C (point.getD i 0))).eval 0 = _
  let c1 : Nat → Polynomial QM31Exact :=
    fun i => (Pi.single l (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)
  let mask : Nat → Polynomial QM31Exact :=
    fun i => (Pi.single l (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 (16 + i))
  let L1 : Polynomial QM31Exact := I3.linearFormPolynomial 3 22 (fun i => C (point.getD i 0))
  unfold I3.selectedMaskPolynomial I3.maskHornerPolynomial
  rw [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow]
  have hsum : (∑ k : Fin 27, (I3.maskCoefficientPolynomial c1 mask k.val * L1 ^ k.val).eval 0) =
      (∑ k : Fin 27,
        I3.maskCoefficients I3.towerBasis (fun i => (c1 i).eval 0) (fun i => (mask i).eval 0) k.val *
          (L1.eval 0) ^ k.val) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.eval_mul, Polynomial.eval_pow,
        I3.maskCoefficientPolynomial_eval c1 mask (fun i => (c1 i).eval 0) (fun i => (mask i).eval 0)
          0 (fun _ _ => rfl) (fun _ _ => rfl)]
  rw [hsum]

private lemma single_poly_eval_zero (l l' : Fin 29) :
    ((Pi.single l (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) l').eval 0 =
      if l' = l then 1 else 0 := by
  by_cases h : l' = l
  · subst h; simp [Pi.single_eq_same]
  · simp [h]

/-- On all 12 A-lanes (`16..25`, `27`, `28`), `Native.weights` (`I3.publicWeight42`)
equals `GuardModel.sourceAWeights` pointwise for every evaluation list `point`. -/
theorem native_weights_eq_sourceAWeights :
    ∀ lane, PTOP.EarlyRows.aLane lane →
      PTOP.Satisfier.Native.weights lane = PTOP.GuardModel.sourceAWeights lane := by
  intro lane ha
  funext point
  change I3.publicWeight42 lane point = PTOP.GuardModel.sourceAWeights lane point
  rw [publicWeight42_eval_form]
  rcases ha with ⟨hlo, hhi⟩ | h27 | h28
  · -- Case 1: M-lanes 16..25
    let m : Fin 10 := ⟨lane.val - 16, by omega⟩
    have hlane_eq : lane = mLane m := by
      apply Fin.ext; dsimp [mLane, m]; omega
    have hne27 : (27 : Fin 29) ≠ lane := by
      intro h; have := congrArg Fin.val h; omega
    have hc1 : ∀ i < 16,
        ((Pi.single lane (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0 *
          I3.towerBasis (i % 4) = 0 := by
      intro i hi
      rw [single_poly_eval_zero]
      have hne : I3.maskIndex41 i ≠ lane := by
        intro h; have := congrArg Fin.val h
        simp only [I3.maskIndex41, Nat.mod_eq_of_lt (by omega : i < 29)] at this; omega
      simp [hne]
    have hmask : ∀ i < 10,
        ((Pi.single lane (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 (16 + i))).eval 0 *
          I3.towerBasis (i % 4) =
          if i = m.val then I3.towerBasis (m.val % 4) else 0 := by
      intro i hi
      rw [single_poly_eval_zero]
      by_cases him : i = m.val
      · subst him
        have heq : I3.maskIndex41 (16 + m.val) = lane := by
          apply Fin.ext
          simp only [I3.maskIndex41, Nat.mod_eq_of_lt (by omega : 16 + m.val < 29), m]
          omega
        simp [heq]
      · have hne : I3.maskIndex41 (16 + i) ≠ lane := by
          intro h; have := congrArg Fin.val h
          simp only [I3.maskIndex41, Nat.mod_eq_of_lt (by omega : 16 + i < 29)] at this
          dsimp [m] at him; omega
        simp [hne, him]
    have hcoeff : ∀ k : Fin 27,
        I3.maskCoefficients I3.towerBasis
          (fun i => ((Pi.single lane (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0)
          (fun i => ((Pi.single lane (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 (16 + i))).eval 0)
          k.val =
          if k.val = mExponent m then I3.towerBasis (m.val % 4) else 0 := by
      intro k
      unfold I3.maskCoefficients
      have hstage1 : ∀ j,
          I3.writerStage (fun _ => (0 : QM31Exact))
            (fun i => ((Pi.single lane (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0 *
              I3.towerBasis (i % 4)) (I3.maskExponent false) 16 j = 0 := by
        intro j
        rw [writerStage_congr_full _ (fun _ => 0) _ (fun _ => 0) _ (fun _ => rfl) 16 hc1 j]
        exact writerStage_zero_all _ 16 j
      rw [writerStage_congr_full _ (fun _ => 0) _ (fun i => if i = m.val then I3.towerBasis (m.val % 4) else 0)
        _ hstage1 10 hmask k.val]
      rw [writerStage_single (I3.maskExponent true) m.val (I3.towerBasis (m.val % 4))
        (fun i hi heq => maskExponent_true_inj i hi m heq) 10 (le_refl 10) k.val]
      simp only [m.isLt, true_and, maskExponent_true_eq_mExponent m]
    have hg0 : ((Pi.single lane (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) 27).eval 0 = 0 := by
      rw [single_poly_eval_zero]; simp [hne27]
    rw [hg0, mul_zero, add_zero]
    let k0 : Fin 27 := ⟨mExponent m, Nat.lt_succ_of_le (mExponent_bound m)⟩
    rw [Finset.sum_eq_single k0]
    · rw [hcoeff k0, if_pos rfl, linearForm_shared_eq, towerBasis_eq_mTower, hlane_eq]
      simp [k0, sourceAWeights, weights_m, mWeight, weightPower]
    · intro k _ hkne
      rw [hcoeff k]
      have hvalne : k.val ≠ mExponent m := fun h => hkne (Fin.ext h)
      simp [hvalne]
    · intro hnot; exact absurd (Finset.mem_univ k0) hnot
  · -- Case 2: G-lane 27
    have hlane27 : lane = 27 := Fin.ext h27
    subst hlane27
    have hc1 : ∀ i < 16,
        ((Pi.single (27 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0 *
          I3.towerBasis (i % 4) = 0 := by
      intro i hi
      rw [single_poly_eval_zero]
      have hne : I3.maskIndex41 i ≠ (27 : Fin 29) := by
        intro h; have := congrArg Fin.val h
        simp only [I3.maskIndex41, Nat.mod_eq_of_lt (by omega : i < 29)] at this; omega
      simp [hne]
    have hmask : ∀ i < 10,
        ((Pi.single (27 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 (16 + i))).eval 0 *
          I3.towerBasis (i % 4) = 0 := by
      intro i hi
      rw [single_poly_eval_zero]
      have hne : I3.maskIndex41 (16 + i) ≠ (27 : Fin 29) := by
        intro h; have := congrArg Fin.val h
        simp only [I3.maskIndex41, Nat.mod_eq_of_lt (by omega : 16 + i < 29)] at this; omega
      simp [hne]
    have hcoeff0 : ∀ k : Fin 27,
        I3.maskCoefficients I3.towerBasis
          (fun i => ((Pi.single (27 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0)
          (fun i => ((Pi.single (27 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 (16 + i))).eval 0)
          k.val = 0 := by
      intro k
      unfold I3.maskCoefficients
      have hstage1 : ∀ j,
          I3.writerStage (fun _ => (0 : QM31Exact))
            (fun i => ((Pi.single (27 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0 *
              I3.towerBasis (i % 4)) (I3.maskExponent false) 16 j = 0 := by
        intro j
        rw [writerStage_congr_full _ (fun _ => 0) _ (fun _ => 0) _ (fun _ => rfl) 16 hc1 j]
        exact writerStage_zero_all _ 16 j
      rw [writerStage_congr_full _ (fun _ => 0) _ (fun _ => 0) _ hstage1 10 hmask k.val]
      exact writerStage_zero_all _ 10 k.val
    have hsum0 : (∑ k : Fin 27,
        I3.maskCoefficients I3.towerBasis
          (fun i => ((Pi.single (27 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0)
          (fun i => ((Pi.single (27 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 (16 + i))).eval 0)
          k.val *
        ((I3.linearFormPolynomial 3 22 (fun i => C (point.getD i 0))).eval 0) ^ k.val) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [hcoeff0 k, zero_mul]
    rw [hsum0, zero_add, single_poly_eval_zero, if_pos rfl, mul_one, linearForm_explicit_eq]
    simp only [sourceAWeights, weights_g, gWeight, weightPower, one_mul, add_comm]
  · -- Case 3: D-lane 28
    have hlane28 : lane = 28 := Fin.ext h28
    subst hlane28
    have hc1 : ∀ i < 16,
        ((Pi.single (28 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0 *
          I3.towerBasis (i % 4) = 0 := by
      intro i hi
      rw [single_poly_eval_zero]
      have hne : I3.maskIndex41 i ≠ (28 : Fin 29) := by
        intro h; have := congrArg Fin.val h
        simp only [I3.maskIndex41, Nat.mod_eq_of_lt (by omega : i < 29)] at this; omega
      simp [hne]
    have hmask : ∀ i < 10,
        ((Pi.single (28 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 (16 + i))).eval 0 *
          I3.towerBasis (i % 4) = 0 := by
      intro i hi
      rw [single_poly_eval_zero]
      have hne : I3.maskIndex41 (16 + i) ≠ (28 : Fin 29) := by
        intro h; have := congrArg Fin.val h
        simp only [I3.maskIndex41, Nat.mod_eq_of_lt (by omega : 16 + i < 29)] at this; omega
      simp [hne]
    have hcoeff0 : ∀ k : Fin 27,
        I3.maskCoefficients I3.towerBasis
          (fun i => ((Pi.single (28 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0)
          (fun i => ((Pi.single (28 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 (16 + i))).eval 0)
          k.val = 0 := by
      intro k
      unfold I3.maskCoefficients
      have hstage1 : ∀ j,
          I3.writerStage (fun _ => (0 : QM31Exact))
            (fun i => ((Pi.single (28 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0 *
              I3.towerBasis (i % 4)) (I3.maskExponent false) 16 j = 0 := by
        intro j
        rw [writerStage_congr_full _ (fun _ => 0) _ (fun _ => 0) _ (fun _ => rfl) 16 hc1 j]
        exact writerStage_zero_all _ 16 j
      rw [writerStage_congr_full _ (fun _ => 0) _ (fun _ => 0) _ hstage1 10 hmask k.val]
      exact writerStage_zero_all _ 10 k.val
    have hsum0 : (∑ k : Fin 27,
        I3.maskCoefficients I3.towerBasis
          (fun i => ((Pi.single (28 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 i)).eval 0)
          (fun i => ((Pi.single (28 : Fin 29) (1 : Polynomial QM31Exact) : Fin 29 → Polynomial QM31Exact) (I3.maskIndex41 (16 + i))).eval 0)
          k.val *
        ((I3.linearFormPolynomial 3 22 (fun i => C (point.getD i 0))).eval 0) ^ k.val) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [hcoeff0 k, zero_mul]
    rw [hsum0, zero_add, single_poly_eval_zero]
    simp [sourceAWeights, weights]

#print axioms native_weights_eq_sourceAWeights

end ManySpend.Quick
end
