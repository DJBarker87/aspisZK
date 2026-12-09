import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # G33 Generic Core: Counting, Algebraic, and Probability Bounds

Mathlib-only development module for G33 refusal-probability bounds:
1. `nonDegenerate_fail_fraction`: `≤ 2 / |K|`
2. `g4c_iff_im_ne_zero` and `g4c_fail_fraction`: `≤ 1 / |K|`
3. `eqCircle_preimage_card_le_three` and `eqCircle_fail_fraction`: `≤ 3 / |K|`
4. `pole_fail_fraction`: `≤ M / |K|`
5. `coset4_collision_fraction_le`: `≤ 693 / 262143` over injective `Fin 22 → Fin 262144`
6. `product_pow8_bound` and `seq_cond_pow8_bound`: 8-attempt bounds under named oracle laws
7. `concrete_budget_le_one_hundredth`: concrete rational sum `≤ 1 / 100`, `(1/100)^8 = 10^-16`. -/

namespace AspisG33.Generic

noncomputable section
open scoped BigOperators
open Classical

/-! ## 1. NonDegenerateCheck (`kappa.im ≠ 0 ∧ alpha0.im ≠ 0`) -/

section NonDegenerate

variable {K : Type*} [Fintype K] [DecidableEq K] [Zero K]

theorem card_snd_eq_zero :
    (Finset.univ.filter (fun x : K × K => x.2 = 0)).card = Fintype.card K := by
  have h : Finset.univ.filter (fun x : K × K => x.2 = 0) =
      Finset.univ.image (fun a : K => (a, (0 : K))) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [h, Finset.card_image_of_injective _ (fun a₁ a₂ h => (Prod.mk.inj h).1), Finset.card_univ]

theorem nonDegenerate_fail_card :
    (Finset.univ.filter (fun p : (K × K) × (K × K) => p.1.2 = 0 ∨ p.2.2 = 0)).card ≤
      2 * (Fintype.card K) ^ 3 := by
  let A := Finset.univ.filter (fun p : (K × K) × (K × K) => p.1.2 = 0)
  let B := Finset.univ.filter (fun p : (K × K) × (K × K) => p.2.2 = 0)
  have hsub : Finset.univ.filter (fun p : (K × K) × (K × K) => p.1.2 = 0 ∨ p.2.2 = 0) ⊆ A ∪ B := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B] at hp ⊢
    exact hp
  have hA : A.card = (Fintype.card K) ^ 3 := by
    have hprod : A = (Finset.univ.filter (fun x : K × K => x.2 = 0)) ×ˢ Finset.univ := by
      ext ⟨x, y⟩; simp [A]
    rw [hprod, Finset.card_product, card_snd_eq_zero, Finset.card_univ, Fintype.card_prod]
    ring
  have hB : B.card = (Fintype.card K) ^ 3 := by
    have hprod : B = Finset.univ ×ˢ (Finset.univ.filter (fun x : K × K => x.2 = 0)) := by
      ext ⟨x, y⟩; simp [B]
    rw [hprod, Finset.card_product, card_snd_eq_zero, Finset.card_univ, Fintype.card_prod]
    ring
  calc (Finset.univ.filter (fun p : (K × K) × (K × K) => p.1.2 = 0 ∨ p.2.2 = 0)).card
      ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ = 2 * (Fintype.card K) ^ 3 := by rw [hA, hB]; ring

theorem nonDegenerate_fail_fraction (hK : 0 < Fintype.card K) :
    ((Finset.univ.filter (fun p : (K × K) × (K × K) => p.1.2 = 0 ∨ p.2.2 = 0)).card : NNRat) /
      ((Fintype.card ((K × K) × (K × K)) : NNRat)) ≤
      (2 : NNRat) / (Fintype.card K : NNRat) := by
  have hcard : Fintype.card ((K × K) × (K × K)) = (Fintype.card K) ^ 4 := by
    simp only [Fintype.card_prod]; ring
  rw [hcard]
  have hKpos : (0 : NNRat) < (Fintype.card K : NNRat) := Nat.cast_pos.mpr hK
  have hK4pos : (0 : NNRat) < ((Fintype.card K : NNRat) ^ 4) := pow_pos hKpos 4
  rw [Nat.cast_pow, div_le_div_iff₀ hK4pos hKpos]
  have hle : ((Finset.univ.filter (fun p : (K × K) × (K × K) => p.1.2 = 0 ∨ p.2.2 = 0)).card : NNRat) ≤
      (2 : NNRat) * (Fintype.card K : NNRat) ^ 3 := by
    exact_mod_cast nonDegenerate_fail_card (K := K)
  calc ((Finset.univ.filter (fun p : (K × K) × (K × K) => p.1.2 = 0 ∨ p.2.2 = 0)).card : NNRat) *
        (Fintype.card K : NNRat)
      ≤ ((2 : NNRat) * (Fintype.card K : NNRat) ^ 3) * (Fintype.card K : NNRat) :=
        mul_le_mul_of_nonneg_right hle (le_of_lt hKpos)
    _ = (2 : NNRat) * (Fintype.card K : NNRat) ^ 4 := by ring

end NonDegenerate

/-! ## 2. G4c: `det(gamma^27, gamma^28) ≠ 0 ↔ gamma.im ≠ 0` -/

section G4c

variable {K : Type*} [Field K]

/-- Quadratic extension arithmetic `(re, im)` with `u^2 = w`. -/
def qmul (w : K) (x y : K × K) : K × K :=
  (x.1 * y.1 + w * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def qpow (w : K) (x : K × K) : ℕ → K × K
  | 0 => (1, 0)
  | n + 1 => qmul w (qpow w x n) x

def qnorm (w : K) (x : K × K) : K :=
  x.1 ^ 2 - w * x.2 ^ 2

theorem qnorm_mul (w : K) (x y : K × K) :
    qnorm w (qmul w x y) = qnorm w x * qnorm w y := by
  simp only [qnorm, qmul]
  ring

theorem qnorm_pow (w : K) (x : K × K) (n : ℕ) :
    qnorm w (qpow w x n) = (qnorm w x) ^ n := by
  induction n with
  | zero => simp [qpow, qnorm]
  | succ n ih => rw [qpow, qnorm_mul, ih, pow_succ]

theorem qnorm_eq_zero_iff (w : K) (hw : ∀ t : K, t ^ 2 ≠ w) (x : K × K) :
    qnorm w x = 0 ↔ x = (0, 0) := by
  constructor
  · intro h
    by_cases h2 : x.2 = 0
    · simp only [qnorm, h2, sq, mul_zero, sub_zero, mul_eq_zero, or_self] at h
      exact Prod.ext h h2
    · exfalso
      have hsq : (x.1 / x.2) ^ 2 = w := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 h2)]
        have : x.1 ^ 2 = w * x.2 ^ 2 := sub_eq_zero.mp h
        exact this
      exact hw (x.1 / x.2) hsq
  · rintro rfl
    simp [qnorm]

theorem g4c_det_eq (w : K) (γ : K × K) (n : ℕ) :
    let g := qpow w γ n
    let d := qpow w γ (n + 1)
    g.1 * d.2 - g.2 * d.1 = γ.2 * (qnorm w γ) ^ n := by
  dsimp only [qpow, qmul]
  have h : (qpow w γ n).1 * ((qpow w γ n).1 * γ.2 + (qpow w γ n).2 * γ.1) -
      (qpow w γ n).2 * ((qpow w γ n).1 * γ.1 + w * (qpow w γ n).2 * γ.2) =
      γ.2 * qnorm w (qpow w γ n) := by
    simp only [qnorm]
    ring
  rw [h, qnorm_pow]

theorem g4c_iff_im_ne_zero (w : K) (hw : ∀ t : K, t ^ 2 ≠ w) (γ : K × K) (n : ℕ) :
    let g := qpow w γ n
    let d := qpow w γ (n + 1)
    g.1 * d.2 - g.2 * d.1 ≠ 0 ↔ γ.2 ≠ 0 := by
  dsimp only
  rw [g4c_det_eq]
  constructor
  · intro h h0
    exact h (by simp [h0])
  · intro him
    have hne : γ ≠ (0, 0) := fun h => him (by rw [h])
    have hnorm : qnorm w γ ≠ 0 := mt (qnorm_eq_zero_iff w hw γ).mp hne
    exact mul_ne_zero him (pow_ne_zero n hnorm)

theorem g4c_fail_fraction [Fintype K] [DecidableEq K] (w : K) (hw : ∀ t : K, t ^ 2 ≠ w) (n : ℕ) :
    ((Finset.univ.filter (fun γ : K × K =>
        let g := qpow w γ n
        let d := qpow w γ (n + 1)
        g.1 * d.2 - g.2 * d.1 = 0)).card : NNRat) /
      ((Fintype.card (K × K) : NNRat)) =
      (1 : NNRat) / (Fintype.card K : NNRat) := by
  have hfilt : Finset.univ.filter (fun γ : K × K =>
        let g := qpow w γ n
        let d := qpow w γ (n + 1)
        g.1 * d.2 - g.2 * d.1 = 0) =
      Finset.univ.filter (fun γ : K × K => γ.2 = 0) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra him
      exact ((g4c_iff_im_ne_zero w hw γ n).mpr him) h
    · intro h0
      by_contra hne
      exact ((g4c_iff_im_ne_zero w hw γ n).mp hne) h0
  rw [hfilt, card_snd_eq_zero, Fintype.card_prod]
  have hKpos : (Fintype.card K : NNRat) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Nat.cast_mul, div_eq_div_iff (mul_ne_zero hKpos hKpos) hKpos]
  ring

end G4c

/-! ## 3. Equal Circle Points (`Pr[circleOf fallback t1 = z0] ≤ 3 / |K|`) -/

section EqCircle

variable {K : Type*} [Field K] [DecidableEq K]

def circleOf (fallback : K × K) (t : K) : K × K :=
  if 1 + t ^ 2 = 0 then fallback
  else ((1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2))

theorem circleOf_inj_off_poles (h2 : (2 : K) ≠ 0) (fallback : K × K) {t₁ t₂ : K}
    (h₁ : 1 + t₁ ^ 2 ≠ 0) (h₂ : 1 + t₂ ^ 2 ≠ 0)
    (heq : circleOf fallback t₁ = circleOf fallback t₂) : t₁ = t₂ := by
  simp only [circleOf, h₁, h₂, ↓reduceIte, Prod.mk.injEq] at heq
  obtain ⟨hx, hy⟩ := heq
  have h1x₁ : 1 + (1 - t₁ ^ 2) / (1 + t₁ ^ 2) = 2 / (1 + t₁ ^ 2) := by
    field_simp; ring
  have h1x₂ : 1 + (1 - t₂ ^ 2) / (1 + t₂ ^ 2) = 2 / (1 + t₂ ^ 2) := by
    field_simp; ring
  have hd : (2 : K) / (1 + t₁ ^ 2) = 2 / (1 + t₂ ^ 2) := by
    rw [← h1x₁, ← h1x₂, hx]
  have hden : 1 + t₁ ^ 2 = 1 + t₂ ^ 2 := by
    have hinv : (1 + t₁ ^ 2)⁻¹ = (1 + t₂ ^ 2)⁻¹ := by
      have hmul := congrArg (fun z => (2 : K)⁻¹ * z) hd
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ h2, one_mul, one_mul] at hmul
      exact hmul
    exact inv_injective hinv
  rw [hden] at hy
  have h2t : 2 * t₁ = 2 * t₂ := by
    have := congrArg (fun z => z * (1 + t₂ ^ 2)) hy
    simpa [div_mul_cancel₀ _ h₂] using this
  exact mul_left_cancel₀ h2 h2t

theorem card_poles_le_two [Fintype K] :
    (Finset.univ.filter (fun t : K => 1 + t ^ 2 = 0)).card ≤ 2 := by
  let p : Polynomial K := Polynomial.X ^ 2 + 1
  have hp : p ≠ 0 := by
    intro h
    have hcoeff : p.coeff 2 = 0 := by rw [h]; simp
    have h1 : p.coeff 2 = 1 := by
      dsimp [p]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      simp
    rw [h1] at hcoeff
    exact one_ne_zero hcoeff
  have hdeg : p.natDegree ≤ 2 := by
    dsimp [p]
    calc (Polynomial.X ^ 2 + (1 : Polynomial K)).natDegree
        ≤ max (Polynomial.X ^ 2 : Polynomial K).natDegree (1 : Polynomial K).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ 2 := by simp [Polynomial.natDegree_X_pow]
  have hsub : Finset.univ.filter (fun t : K => 1 + t ^ 2 = 0) ⊆ p.roots.toFinset := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    simp [p, add_comm, ht]
  calc (Finset.univ.filter (fun t : K => 1 + t ^ 2 = 0)).card
      ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ 2 := hdeg

theorem eqCircle_preimage_card_le_three [Fintype K] (h2 : (2 : K) ≠ 0)
    (fallback z₀ : K × K) :
    (Finset.univ.filter (fun t : K => circleOf fallback t = z₀)).card ≤ 3 := by
  let poles := Finset.univ.filter (fun t : K => 1 + t ^ 2 = 0)
  let nonpoles := Finset.univ.filter (fun t : K => 1 + t ^ 2 ≠ 0 ∧ circleOf fallback t = z₀)
  have hsub : Finset.univ.filter (fun t : K => circleOf fallback t = z₀) ⊆ poles ∪ nonpoles := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, poles, nonpoles] at ht ⊢
    by_cases h : 1 + t ^ 2 = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, ht⟩
  have hnp : nonpoles.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpoles] at ha hb
    exact circleOf_inj_off_poles h2 fallback ha.1 hb.1 (ha.2.trans hb.2.symm)
  calc (Finset.univ.filter (fun t : K => circleOf fallback t = z₀)).card
      ≤ (poles ∪ nonpoles).card := Finset.card_le_card hsub
    _ ≤ poles.card + nonpoles.card := Finset.card_union_le poles nonpoles
    _ ≤ 2 + 1 := Nat.add_le_add card_poles_le_two hnp
    _ = 3 := rfl

theorem eqCircle_fail_fraction [Fintype K] (h2 : (2 : K) ≠ 0) (fallback z₀ : K × K) :
    ((Finset.univ.filter (fun t : K => circleOf fallback t = z₀)).card : NNRat) /
      (Fintype.card K : NNRat) ≤
      (3 : NNRat) / (Fintype.card K : NNRat) := by
  have hKpos : (0 : NNRat) < (Fintype.card K : NNRat) := Nat.cast_pos.mpr Fintype.card_pos
  exact div_le_div_of_nonneg_right (by exact_mod_cast eqCircle_preimage_card_le_three h2 fallback z₀)
    (le_of_lt hKpos)

end EqCircle

/-! ## 4. Pole Test (`Pr[chi ∈ bad] ≤ M / |K|`) -/

theorem pole_fail_fraction {K : Type*} [Fintype K] [DecidableEq K]
    (bad : Finset K) (M : ℕ) (hM : bad.card ≤ M) :
    (bad.card : NNRat) / (Fintype.card K : NNRat) ≤ (M : NNRat) / (Fintype.card K : NNRat) := by
  by_cases hK : Fintype.card K = 0
  · simp [hK]
  · have hKpos : (0 : NNRat) < (Fintype.card K : NNRat) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hM) (le_of_lt hKpos)

/-! ## 5. 4-Coset Collision Bound (`693 / 262143` over injective `Fin 22 → Fin 262144`) -/

section Coset4

/-- Two distinct query indices collide in the same 4-coset (`q i / 4 = q j / 4`). -/
def HasCoset4CollisionN {k B : ℕ} (q : Fin k → Fin (4 * B)) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧ (q i).val / 4 = (q j).val / 4

/-- Specialization to Aspis parameters (`k = 22`, `4 * B = 262144`). -/
abbrev HasCoset4Collision (q : Fin 22 → Fin 262144) : Prop :=
  HasCoset4CollisionN (k := 22) (B := 65536) q

/-- Count of `y : Fin (4 * B)` in the same 4-coset as `x` with `y ≠ x` is `3`. -/
theorem card_same_coset4_ne (B : ℕ) (x : Fin (4 * B)) :
    (Finset.univ.filter (fun y : Fin (4 * B) => y ≠ x ∧ y.val / 4 = x.val / 4)).card = 3 := by
  let q := x.val / 4
  have hq : 4 * q + 3 < 4 * B := by omega
  let S : Finset (Fin (4 * B)) :=
    {⟨4 * q, by omega⟩, ⟨4 * q + 1, by omega⟩, ⟨4 * q + 2, by omega⟩, ⟨4 * q + 3, by omega⟩}
  have hS_eq : Finset.univ.filter (fun y : Fin (4 * B) => y.val / 4 = q) = S := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hS_card : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [Fin.ext_iff] <;> omega
  have hxS : x ∈ S := by
    rw [← hS_eq]
    simp [q]
  have hfilt : Finset.univ.filter (fun y : Fin (4 * B) => y ≠ x ∧ y.val / 4 = x.val / 4) =
      S.erase x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ← hS_eq]
    rfl
  rw [hfilt, Finset.card_erase_of_mem hxS, hS_card]

theorem card_lt_pairs (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  have hpart : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card +
      (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card +
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n * n := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
    have hdisj2 : Disjoint ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with h | h <;> omega
    have hunion : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsym : (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp; exact ⟨(p.2, p.1), by simpa using hp, rfl⟩
  have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
    have h : Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) =
        Finset.univ.image (fun x : Fin n => (x, x)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [h, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1),
      Finset.card_univ, Fintype.card_fin]
  rw [hsym, hdiag] at hpart
  cases n with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at hpart
    simp only [Nat.zero_sub, Nat.zero_mul, Nat.zero_div]
    omega
  | succ m =>
    have h2 : 2 * (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2)).card =
        (m + 1) * m := by
      have hm : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
    simp only [Nat.add_sub_cancel]
    rw [← h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Abstract union bound over `Fin k` pairs: if each pair `(i, j)` (`i < j`) has collision
probability at most `pPair`, then `HasCoset4CollisionN` has probability at most `(k*(k-1)/2) * pPair`. -/
theorem coset4_union_bound {Ω : Type*} [Fintype Ω] {k B : ℕ}
    (qOf : Ω → Fin k → Fin (4 * B)) (pPair : NNRat)
    (hPair : ∀ i j : Fin k, i < j →
      ((Finset.univ.filter (fun ω : Ω => (qOf ω i).val / 4 = (qOf ω j).val / 4)).card : NNRat) /
        (Fintype.card Ω : NNRat) ≤ pPair) :
    ((Finset.univ.filter (fun ω : Ω => HasCoset4CollisionN (qOf ω))).card : NNRat) /
      (Fintype.card Ω : NNRat) ≤ ((k * (k - 1) / 2 : ℕ) : NNRat) * pPair := by
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 < p.2)
  have hpairs_card : pairs.card = k * (k - 1) / 2 := card_lt_pairs k
  have hsub : Finset.univ.filter (fun ω : Ω => HasCoset4CollisionN (qOf ω)) ⊆
      pairs.biUnion (fun p => Finset.univ.filter (fun ω : Ω => (qOf ω p.1).val / 4 = (qOf ω p.2).val / 4)) := by
    intro ω hω
    obtain ⟨i, j, hne, heq⟩ := (Finset.mem_filter.mp hω).2
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩
  by_cases hΩ : Fintype.card Ω = 0
  · simp [hΩ]
  have hΩpos : (0 : NNRat) < (Fintype.card Ω : NNRat) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΩ)
  calc ((Finset.univ.filter (fun ω : Ω => HasCoset4CollisionN (qOf ω))).card : NNRat) /
        (Fintype.card Ω : NNRat)
      ≤ ((pairs.biUnion (fun p => Finset.univ.filter (fun ω : Ω =>
          (qOf ω p.1).val / 4 = (qOf ω p.2).val / 4))).card : NNRat) / (Fintype.card Ω : NNRat) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (le_of_lt hΩpos)
    _ ≤ (∑ p ∈ pairs, ((Finset.univ.filter (fun ω : Ω =>
          (qOf ω p.1).val / 4 = (qOf ω p.2).val / 4)).card : NNRat)) / (Fintype.card Ω : NNRat) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hΩpos)
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ p ∈ pairs, ((Finset.univ.filter (fun ω : Ω =>
          (qOf ω p.1).val / 4 = (qOf ω p.2).val / 4)).card : NNRat) / (Fintype.card Ω : NNRat) := by
        rw [Finset.sum_div]
    _ ≤ ∑ _p ∈ pairs, pPair := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs] at hp
        exact hPair p.1 p.2 hp
    _ = (pairs.card : NNRat) * pPair := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((k * (k - 1) / 2 : ℕ) : NNRat) * pPair := by rw [hpairs_card]

def fin2EmbEquiv (N : ℕ) :
    (Fin 2 ↪ Fin N) ≃ Σ x : Fin N, {y : Fin N // y ≠ x} where
  toFun e := ⟨e 0, ⟨e 1, fun h => (by decide : (1 : Fin 2) ≠ 0) (e.injective h)⟩⟩
  invFun p := ⟨![p.1, p.2.1], by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h.symm p.2.2
    · exact absurd h p.2.2
    · rfl⟩
  left_inv e := by
    apply DFunLike.ext; intro k
    fin_cases k <;> rfl
  right_inv p := by
    rcases p with ⟨x, ⟨y, hy⟩⟩
    rfl

theorem card_fin2_embedding (N : ℕ) :
    Fintype.card (Fin 2 ↪ Fin N) = N * (N - 1) := by
  rw [Fintype.card_congr (fin2EmbEquiv N), Fintype.card_sigma]
  have hne : ∀ x : Fin N, Fintype.card {y : Fin N // y ≠ x} = N - 1 := by
    intro x
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp [hne]

/-- Exact parametric pairwise 4-coset collision probability over `Fin k ↪ Fin (4 * B)`. -/
theorem card_inj_coset4_pair_param {k B : ℕ} (hkB : k ≤ 4 * B) (hB : 0 < B)
    (i j : Fin k) (hij : i < j) :
    ((Finset.univ.filter (fun q : Fin k ↪ Fin (4 * B) => (q i).val / 4 = (q j).val / 4)).card : NNRat) /
      (Fintype.card (Fin k ↪ Fin (4 * B)) : NNRat) = (3 : NNRat) / ((4 * B - 1 : ℕ) : NNRat) := by
  let ijEmb : Fin 2 ↪ Fin k :=
    ⟨![i, j], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [ne_of_lt hij, ne_of_gt hij]⟩
  let π : (Fin k ↪ Fin (4 * B)) → (Fin 2 ↪ Fin (4 * B)) := fun q => ijEmb.trans q
  have hfiber_eq : ∀ e₁ e₂ : Fin 2 ↪ Fin (4 * B),
      (Finset.univ.filter (fun q => π q = e₁)).card =
      (Finset.univ.filter (fun q => π q = e₂)).card := by
    intro e₁ e₂
    let σ₁ := Equiv.swap (e₁ 0) (e₂ 0)
    let σ₂ := Equiv.swap (σ₁ (e₁ 1)) (e₂ 1)
    let σ : Equiv.Perm (Fin (4 * B)) := σ₁.trans σ₂
    have hσ0 : σ (e₁ 0) = e₂ 0 := by
      dsimp [σ, σ₁, σ₂]
      rw [Equiv.swap_apply_left]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        have : e₁ 0 = e₁ 1 := σ₁.injective (by rw [Equiv.swap_apply_left, h])
        exact (by decide : (0 : Fin 2) ≠ 1) (e₁.injective this)
      · exact fun h => (by decide : (0 : Fin 2) ≠ 1) (e₂.injective h)
    have hσ1 : σ (e₁ 1) = e₂ 1 := by
      dsimp [σ, σ₁, σ₂]
      exact Equiv.swap_apply_left _ _
    have hbij : ∀ q : Fin k ↪ Fin (4 * B), π (q.trans σ.toEmbedding) = e₂ ↔ π q = e₁ := by
      intro q
      constructor
      · intro h
        apply DFunLike.ext; intro m
        have hk : σ (q (ijEmb m)) = e₂ m := DFunLike.congr_fun h m
        fin_cases m
        · exact σ.injective (hk.trans hσ0.symm)
        · exact σ.injective (hk.trans hσ1.symm)
      · intro h
        apply DFunLike.ext; intro m
        have hk : q (ijEmb m) = e₁ m := DFunLike.congr_fun h m
        change σ (q (ijEmb m)) = e₂ m
        rw [hk]
        fin_cases m
        · exact hσ0
        · exact hσ1
    refine Finset.card_bij (fun q _ => q.trans σ.toEmbedding) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact (hbij q).mpr hq
    · intro q₁ _ q₂ _ h
      apply DFunLike.ext; intro m
      exact σ.injective (DFunLike.congr_fun h m)
    · intro q hq
      refine ⟨q.trans σ.symm.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [← hbij]
        have hcomp : (q.trans σ.symm.toEmbedding).trans σ.toEmbedding = q := by
          apply DFunLike.ext; intro m; simp
        rw [hcomp]
        exact hq
      · apply DFunLike.ext; intro m; simp
  let e₀ : Fin 2 ↪ Fin (4 * B) :=
    ⟨fun m => ⟨m.val, by omega⟩, fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  let c := (Finset.univ.filter (fun q => π q = e₀)).card
  have htotal : Fintype.card (Fin k ↪ Fin (4 * B)) = Fintype.card (Fin 2 ↪ Fin (4 * B)) * c := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have : ∀ e ∈ (Finset.univ : Finset (Fin 2 ↪ Fin (4 * B))),
        (Finset.univ.filter (fun q => π q = e)).card = c := fun e _ => hfiber_eq e e₀
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let bad2 : Finset (Fin 2 ↪ Fin (4 * B)) :=
    Finset.univ.filter (fun e => (e 0).val / 4 = (e 1).val / 4)
  have hbad_eq : (Finset.univ.filter (fun q : Fin k ↪ Fin (4 * B) => (q i).val / 4 = (q j).val / 4)).card =
      bad2.card * c := by
    have hmap : ∀ q ∈ Finset.univ.filter (fun q : Fin k ↪ Fin (4 * B) => (q i).val / 4 = (q j).val / 4),
        π q ∈ bad2 := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad2, π, ijEmb] at hq ⊢
      exact hq
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have : ∀ e ∈ bad2,
        ((Finset.univ.filter (fun q : Fin k ↪ Fin (4 * B) => (q i).val / 4 = (q j).val / 4)).filter
          (fun q => π q = e)).card = c := by
      intro e he
      have he' : (e 0).val / 4 = (e 1).val / 4 := (Finset.mem_filter.mp he).2
      have hsub : (Finset.univ.filter (fun q : Fin k ↪ Fin (4 * B) => (q i).val / 4 = (q j).val / 4)).filter
          (fun q => π q = e) = Finset.univ.filter (fun q => π q = e) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          have h0 : q i = e 0 := DFunLike.congr_fun h 0
          have h1 : q j = e 1 := DFunLike.congr_fun h 1
          rw [h0, h1]; exact he'
      rw [hsub]
      exact hfiber_eq e e₀
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have hcard2 : Fintype.card (Fin 2 ↪ Fin (4 * B)) = (4 * B) * (4 * B - 1) :=
    card_fin2_embedding (4 * B)
  have hbad2_card : bad2.card = (4 * B) * 3 := by
    have hbij : bad2.card =
        (Finset.univ.sigma (fun x : Fin (4 * B) =>
          Finset.univ.filter (fun y : Fin (4 * B) => y ≠ x ∧ y.val / 4 = x.val / 4))).card := by
      refine Finset.card_bij (fun e _ => ⟨e 0, e 1⟩) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad2] at he
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun h => (by decide : (1 : Fin 2) ≠ 0) (e.injective h), he.symm⟩
      · intro e₁ _ e₂ _ h
        apply DFunLike.ext; intro m
        have h0 : e₁ 0 = e₂ 0 := congrArg Sigma.fst h
        have h1 : e₁ 1 = e₂ 1 := eq_of_heq (Sigma.ext_iff.mp h).2
        fin_cases m
        · exact h0
        · exact h1
      · intro ⟨x, y⟩ hxy
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy
        let e : Fin 2 ↪ Fin (4 * B) :=
          ⟨![x, y], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [hxy.1, hxy.1.symm]⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.2.symm⟩, rfl⟩
    rw [hbij, Finset.card_sigma]
    have h3 : ∀ x ∈ (Finset.univ : Finset (Fin (4 * B))),
        (Finset.univ.filter (fun y : Fin (4 * B) => y ≠ x ∧ y.val / 4 = x.val / 4)).card = 3 :=
      fun x _ => card_same_coset4_ne B x
    calc ∑ x : Fin (4 * B),
          (Finset.univ.filter (fun y : Fin (4 * B) => y ≠ x ∧ y.val / 4 = x.val / 4)).card
        = ∑ _x : Fin (4 * B), 3 := Finset.sum_congr rfl h3
      _ = 4 * B * 3 := by simp
  have hc_ne : c ≠ 0 := by
    have hq0 : Nonempty (Fin k ↪ Fin (4 * B)) :=
      ⟨⟨fun m => ⟨m.val, by omega⟩, fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩⟩
    have htot_pos : 0 < Fintype.card (Fin k ↪ Fin (4 * B)) := Fintype.card_pos
    intro hc0
    rw [hc0, mul_zero] at htotal
    omega
  rw [hbad_eq, htotal, hbad2_card, hcard2]
  have hcQ : (c : NNRat) ≠ 0 := Nat.cast_ne_zero.mpr hc_ne
  have h4B : ((4 * B : ℕ) : NNRat) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4B1 : ((4 * B - 1 : ℕ) : NNRat) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul (4 * B * 3) c, Nat.cast_mul (4 * B) 3,
      Nat.cast_mul (4 * B * (4 * B - 1)) c, Nat.cast_mul (4 * B) (4 * B - 1)]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h4B h4B1) hcQ) h4B1]
  norm_num
  ring

theorem coset4_collision_fraction_le :
    ((Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) => HasCoset4CollisionN q)).card : NNRat) /
      (Fintype.card (Fin 22 ↪ Fin (4 * 65536)) : NNRat) ≤ (693 : NNRat) / 262143 := by
  have h := coset4_union_bound (k := 22) (B := 65536)
    (fun q : Fin 22 ↪ Fin (4 * 65536) => (q : Fin 22 → Fin (4 * 65536)))
    ((3 : NNRat) / ((4 * 65536 - 1 : ℕ) : NNRat))
    (fun i j hij => le_of_eq (card_inj_coset4_pair_param (k := 22) (B := 65536) (by omega) (by omega) i j hij))
  exact h.trans (by norm_num)

end Coset4

/-! ## 6. 8-Attempt Bounds Under Explicit Oracle Laws -/

section EightAttempts

/-- Sequential conditional bound (NO independence assumption):
if `μ(A_0 ∩ ... ∩ A_{k-1} ∩ A_k) ≤ p * μ(A_0 ∩ ... ∩ A_{k-1})` for all `k < n`,
then `μ(⋂_{k < n} A_k) ≤ p^n * μ(univ)`. -/
theorem seq_cond_pow_bound (n : ℕ) (p : NNRat) (m : ℕ → NNRat)
    (h0 : m 0 ≤ 1)
    (hstep : ∀ k < n, m (k + 1) ≤ p * m k) :
    m n ≤ p ^ n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    calc m (n + 1) ≤ p * m n := hstep n (Nat.lt_succ_self n)
      _ ≤ p * p ^ n := mul_le_mul_of_nonneg_left (ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))) (zero_le' : 0 ≤ p)
      _ = p ^ (n + 1) := by rw [pow_succ']

/-- Joint 8-attempt refusal bound without independence, with explicit collision error `epsColl`:
if `m 0 ≤ 1`, `m (k + 1) ≤ p * m k` for `k < 8` (conditional per-attempt refusal off `BadColl`),
and `allEight ≤ m 8 + epsColl`, then `allEight ≤ p^8 + epsColl`. -/
theorem seq_cond_pow8_bound (p epsColl allEight : NNRat) (m : ℕ → NNRat)
    (h0 : m 0 ≤ 1)
    (hstep : ∀ k < 8, m (k + 1) ≤ p * m k)
    (hsplit : allEight ≤ m 8 + epsColl) :
    allEight ≤ p ^ 8 + epsColl :=
  le_trans hsplit (add_le_add (seq_cond_pow_bound 8 p m h0 hstep) le_rfl)

/-- Product-law 8-attempt bound: if `Pr[all 8 refused] = p_attempt^8` and `p_attempt ≤ p`,
then `Pr[all 8 refused] ≤ p^8`. -/
theorem product_pow8_bound (p_attempt p : NNRat) (hp : p_attempt ≤ p) :
    p_attempt ^ 8 ≤ p ^ 8 :=
  pow_le_pow_left₀ (zero_le' : 0 ≤ p_attempt) hp 8

end EightAttempts

/-! ## 7. Concrete Rational Budget Arithmetic (`P = 2^31 - 1`) -/

def P_M31 : ℕ := 2147483647

/-- Sum of all individually bounded per-attempt refusal terms at `P = 2^31 - 1`. -/
def concretePerAttemptBound : NNRat :=
  (34816 : NNRat) / (2 ^ 496) +
  (4096 : NNRat) / (2 ^ 496) +
  (4096 : NNRat) / (P_M31 ^ 4) +
  (42 : NNRat) / P_M31 +
  (1760 : NNRat) / P_M31 +
  (13770396 : NNRat) / P_M31 +
  (3 : NNRat) / (P_M31 ^ 4) +
  (1 : NNRat) / (2 ^ 454) +
  (9952 : NNRat) / P_M31 +
  (1 : NNRat) / (P_M31 ^ 4) +
  (693 : NNRat) / 262143 +
  (2 : NNRat) / (P_M31 ^ 4)

theorem concretePerAttemptBound_le_one_hundredth :
    concretePerAttemptBound ≤ (1 : NNRat) / 100 := by
  unfold concretePerAttemptBound P_M31
  have h2_496 : ((2 : NNRat) ^ 30) ≤ (2 : NNRat) ^ 496 :=
    pow_le_pow_right₀ (by norm_num) (by decide : 30 ≤ 496)
  have h2_454 : ((2 : NNRat) ^ 30) ≤ (2 : NNRat) ^ 454 :=
    pow_le_pow_right₀ (by norm_num) (by decide : 30 ≤ 454)
  have hP4 : ((2 : NNRat) ^ 30) ≤ (2147483647 : NNRat) ^ 4 := by norm_num
  have h1 : (34816 : NNRat) / (2 ^ 496) ≤ (34816 : NNRat) / (2 ^ 30) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2_496
  have h2 : (4096 : NNRat) / (2 ^ 496) ≤ (4096 : NNRat) / (2 ^ 30) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2_496
  have h3 : (4096 : NNRat) / (2147483647 ^ 4) ≤ (4096 : NNRat) / (2 ^ 30) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP4
  have h4 : (3 : NNRat) / (2147483647 ^ 4) ≤ (3 : NNRat) / (2 ^ 30) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP4
  have h5 : (1 : NNRat) / (2 ^ 454) ≤ (1 : NNRat) / (2 ^ 30) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2_454
  have h6 : (1 : NNRat) / (2147483647 ^ 4) ≤ (1 : NNRat) / (2 ^ 30) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP4
  have h7 : (2 : NNRat) / (2147483647 ^ 4) ≤ (2 : NNRat) / (2 ^ 30) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP4
  calc (34816 : NNRat) / 2 ^ 496 + 4096 / 2 ^ 496 + 4096 / 2147483647 ^ 4 +
        42 / 2147483647 + 1760 / 2147483647 + 13770396 / 2147483647 +
        3 / 2147483647 ^ 4 + 1 / 2 ^ 454 + 9952 / 2147483647 +
        1 / 2147483647 ^ 4 + 693 / 262143 + 2 / 2147483647 ^ 4
      ≤ 34816 / 2 ^ 30 + 4096 / 2 ^ 30 + 4096 / 2 ^ 30 +
        42 / 2147483647 + 1760 / 2147483647 + 13770396 / 2147483647 +
        3 / 2 ^ 30 + 1 / 2 ^ 30 + 9952 / 2147483647 +
        1 / 2 ^ 30 + 693 / 262143 + 2 / 2 ^ 30 := by
        gcongr
    _ ≤ (1 : NNRat) / 100 := by rw [← NNRat.coe_le_coe]; push_cast; norm_num

theorem one_hundredth_pow8 :
    ((1 : NNRat) / 100) ^ 8 = (1 : NNRat) / 10000000000000000 := by
  norm_num

theorem one_tenth_pow8 :
    ((1 : NNRat) / 10) ^ 8 = (1 : NNRat) / 100000000 := by
  norm_num

end
end AspisG33.Generic
