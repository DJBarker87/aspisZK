import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Card
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

set_option autoImplicit false

noncomputable section
open scoped BigOperators
open Finset MvPolynomial Matrix

namespace AspisG34.RankGeneric

private theorem two_block_nnrat_arith (tot badT cs ct r1 r2 : NNRat)
    (hcs : 0 < cs) (hct : 0 < ct)
    (h1 : tot ≤ badT * cs + ct * (r1 * cs))
    (h2 : badT / ct ≤ r2) :
    tot / (cs * ct) ≤ r1 + r2 := by
  have hT_mul : badT ≤ r2 * ct := (div_le_iff₀ hct).mp h2
  have h3 : badT * cs ≤ (r2 * ct) * cs := mul_le_mul_of_nonneg_right hT_mul (le_of_lt hcs)
  have h4 : badT * cs + ct * (r1 * cs) ≤ (r2 * ct) * cs + ct * (r1 * cs) :=
    add_le_add h3 (le_refl (ct * (r1 * cs)))
  have h5 : (r2 * ct) * cs + ct * (r1 * cs) = (r1 + r2) * (cs * ct) := by
    have a1 : (r2 * ct) * cs = r2 * (cs * ct) := by rw [mul_assoc, mul_comm ct cs]
    have a2 : ct * (r1 * cs) = r1 * (cs * ct) := by rw [mul_left_comm, mul_comm ct cs]
    rw [a1, a2, add_comm, ← add_mul]
  rw [div_le_iff₀ (mul_pos hcs hct)]
  exact (h1.trans h4).trans_eq h5

attribute [local instance] Classical.propDecidable Classical.decEq

/-! ## 1. Block-upper-triangular full-rank reduction (4 blocks: `n0`, `m`, `m`, `m`) -/

theorem mulVec_eq_zero_of_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) (v : Fin n → K) (hv : A.mulVec v = 0) :
    v = 0 := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
  obtain ⟨B, hBA⟩ := hu.exists_left_inv
  have h1 : (B * A).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [hBA, Matrix.one_mulVec] at h1
  exact h1

theorem det_ne_zero_of_mulVec_inj {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (hinj : ∀ v : ι → K, M.mulVec v = 0 → v = 0) :
    M.det ≠ 0 := by
  have hlin : Function.Injective M.mulVecLin := by
    intro u w h
    have hsub : M.mulVec (u - w) = 0 := by
      change M.mulVecLin (u - w) = 0
      rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hinj (u - w) hsub)
  have hsurj : Function.Surjective M.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hlin
  obtain ⟨N, hMN⟩ : ∃ N : Matrix ι ι K, M * N = 1 := by
    let f : ι → (ι → K) := fun j => Classical.choose (hsurj (Pi.single j 1))
    refine ⟨Matrix.of (fun i j => f j i), ?_⟩
    ext i j
    have hf : M.mulVec (f j) = Pi.single j 1 := Classical.choose_spec (hsurj (Pi.single j 1))
    have hi := congrFun hf i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
  intro hd
  have h1 : (M * N).det = 1 := by rw [hMN, Matrix.det_one]
  rw [Matrix.det_mul, hd, zero_mul] at h1
  exact zero_ne_one h1

theorem block_upper4_det_ne_zero {K : Type*} [Field K] {n0 m : ℕ}
    (M : Matrix (Fin n0 ⊕ Fin 3 × Fin m) (Fin n0 ⊕ Fin 3 × Fin m) K)
    (hzero0 : ∀ (s : Fin 3) (i : Fin m) (j : Fin n0), M (Sum.inr (s, i)) (Sum.inl j) = 0)
    (hzero : ∀ (s t : Fin 3) (i j : Fin m), s ≠ t → M (Sum.inr (s, i)) (Sum.inr (t, j)) = 0)
    (hB0 : (Matrix.of fun i j : Fin n0 => M (Sum.inl i) (Sum.inl j)).det ≠ 0)
    (hVs : ∀ s : Fin 3, (Matrix.of fun i j : Fin m => M (Sum.inr (s, i)) (Sum.inr (s, j))).det ≠ 0) :
    M.det ≠ 0 := by
  apply det_ne_zero_of_mulVec_inj
  intro v hv
  have hvs : ∀ s : Fin 3, (fun j : Fin m => v (Sum.inr (s, j))) = 0 := by
    intro s
    apply mulVec_eq_zero_of_det_ne_zero (Matrix.of fun i j : Fin m => M (Sum.inr (s, i)) (Sum.inr (s, j))) (hVs s)
    funext i
    have hrow := congrFun hv (Sum.inr (s, i))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hrow ⊢
    have hL : ∑ j : Fin n0, M (Sum.inr (s, i)) (Sum.inl j) * v (Sum.inl j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hzero0 s i j, zero_mul]
    rw [hL, zero_add, Fintype.sum_prod_type] at hrow
    have hR : ∑ t : Fin 3, ∑ j : Fin m, M (Sum.inr (s, i)) (Sum.inr (t, j)) * v (Sum.inr (t, j)) =
        ∑ j : Fin m, M (Sum.inr (s, i)) (Sum.inr (s, j)) * v (Sum.inr (s, j)) := by
      rw [Finset.sum_eq_single s]
      · intro t _ hts
        exact Finset.sum_eq_zero fun j _ => by rw [hzero s t i j hts.symm, zero_mul]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hR] at hrow
    exact hrow
  have hv0 : (fun j : Fin n0 => v (Sum.inl j)) = 0 := by
    apply mulVec_eq_zero_of_det_ne_zero (Matrix.of fun i j : Fin n0 => M (Sum.inl i) (Sum.inl j)) hB0
    funext i
    have hrow := congrFun hv (Sum.inl i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hrow ⊢
    have hR : ∑ p : Fin 3 × Fin m, M (Sum.inl i) (Sum.inr p) * v (Sum.inr p) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        have hp : v (Sum.inr (p.1, p.2)) = 0 := congrFun (hvs p.1) p.2
        rw [hp, mul_zero]
    rw [hR, add_zero] at hrow
    exact hrow
  funext x
  rcases x with j | ⟨s, j⟩
  · exact congrFun hv0 j
  · exact congrFun (hvs s) j

theorem rank_eq_of_left_mul_submatrix_det_ne_zero {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {N : ℕ}
    (L M : Matrix (Fin N) (Fin N) K) (eR eC : ι ≃ Fin N)
    (hsub : ((L * M).submatrix eR eC).det ≠ 0) :
    M.rank = N := by
  have h1 : (L * M).det ≠ 0 := by
    intro h0
    have hperm : ((L * M).submatrix eR eC).det =
        (L * M).det * (Equiv.Perm.sign (eR.symm.trans eC) : K) := by
      have heq : (L * M).submatrix eR eC = ((L * M).submatrix id (eR.symm.trans eC)).submatrix eR eR := by
        ext i j; simp
      rw [heq, Matrix.det_submatrix_equiv_self, Matrix.det_permute', mul_comm]
    rw [h0, zero_mul] at hperm
    exact hsub hperm
  rw [Matrix.det_mul] at h1
  have hM : M.det ≠ 0 := fun h0 => h1 (by rw [h0, mul_zero])
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM)
  simpa using Matrix.rank_of_isUnit M hu

/-! ## 2. Two-Block Schwartz-Zippel directly on `MvPolynomial σ (MvPolynomial τ K)` -/

/-- Coefficient-polynomial degree of `p ∈ (K[τ])[σ]` in the `τ`-variables. -/
def coeffDeg {K : Type*} [CommRing K] {σ τ : Type*}
    (p : MvPolynomial σ (MvPolynomial τ K)) : ℕ :=
  p.support.sup (fun m => (p.coeff m).totalDegree)

theorem coeff_totalDegree_le_coeffDeg {K : Type*} [CommRing K] {σ τ : Type*}
    (p : MvPolynomial σ (MvPolynomial τ K)) (m : σ →₀ ℕ) :
    (p.coeff m).totalDegree ≤ coeffDeg p := by
  by_cases hm : m ∈ p.support
  · exact Finset.le_sup (f := fun m => (p.coeff m).totalDegree) hm
  · have h0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [h0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

theorem coeffDeg_le_iff {K : Type*} [CommRing K] {σ τ : Type*}
    (p : MvPolynomial σ (MvPolynomial τ K)) (d : ℕ) :
    coeffDeg p ≤ d ↔ ∀ m : σ →₀ ℕ, (p.coeff m).totalDegree ≤ d := by
  constructor
  · intro h m
    exact (coeff_totalDegree_le_coeffDeg p m).trans h
  · intro h
    exact Finset.sup_le fun m _ => h m

theorem coeffDeg_C {K : Type*} [CommRing K] {σ τ : Type*} (q : MvPolynomial τ K) :
    coeffDeg (C q : MvPolynomial σ (MvPolynomial τ K)) ≤ q.totalDegree := by
  rw [coeffDeg_le_iff]
  intro m
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact le_rfl
  · simp

theorem coeffDeg_X {K : Type*} [CommRing K] {σ τ : Type*} (i : σ) :
    coeffDeg (X i : MvPolynomial σ (MvPolynomial τ K)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [coeffDeg_le_iff]
  intro m
  rw [MvPolynomial.coeff_X]
  split_ifs <;> simp

theorem coeffDeg_add {K : Type*} [CommRing K] {σ τ : Type*}
    (p q : MvPolynomial σ (MvPolynomial τ K)) :
    coeffDeg (p + q) ≤ max (coeffDeg p) (coeffDeg q) := by
  rw [coeffDeg_le_iff]
  intro m
  have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  rw [hadd]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le_max (coeff_totalDegree_le_coeffDeg p m) (coeff_totalDegree_le_coeffDeg q m))

theorem coeffDeg_neg {K : Type*} [CommRing K] {σ τ : Type*}
    (p : MvPolynomial σ (MvPolynomial τ K)) :
    coeffDeg (-p) ≤ coeffDeg p := by
  rw [coeffDeg_le_iff]
  intro m
  have hneg_coeff : (-p).coeff m = -(p.coeff m) := by simp
  rw [hneg_coeff]
  have hneg : (-p.coeff m).totalDegree ≤ (p.coeff m).totalDegree := by
    rw [show -p.coeff m = (-1 : ℤ) • p.coeff m by simp]
    exact MvPolynomial.totalDegree_smul_le _ _
  exact hneg.trans (coeff_totalDegree_le_coeffDeg p m)

theorem coeffDeg_sub {K : Type*} [CommRing K] {σ τ : Type*}
    (p q : MvPolynomial σ (MvPolynomial τ K)) :
    coeffDeg (p - q) ≤ max (coeffDeg p) (coeffDeg q) := by
  rw [sub_eq_add_neg]
  exact (coeffDeg_add p (-q)).trans (max_le_max_left _ (coeffDeg_neg q))

theorem coeffDeg_smul_int {K : Type*} [CommRing K] {σ τ : Type*} (z : ℤ)
    (p : MvPolynomial σ (MvPolynomial τ K)) :
    coeffDeg (z • p) ≤ coeffDeg p := by
  rw [coeffDeg_le_iff]
  intro m
  rw [MvPolynomial.coeff_smul]
  exact (MvPolynomial.totalDegree_smul_le z (p.coeff m)).trans (coeff_totalDegree_le_coeffDeg p m)

theorem totalDegree_finset_sum_le' {R : Type*} [CommRing R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (B : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi)))

theorem totalDegree_finset_prod_le' {R : Type*} [CommRing R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, d i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi)))

theorem coeffDeg_mul {K : Type*} [CommRing K] {σ τ : Type*}
    (p q : MvPolynomial σ (MvPolynomial τ K)) :
    coeffDeg (p * q) ≤ coeffDeg p + coeffDeg q := by
  rw [coeffDeg_le_iff]
  intro m
  rw [MvPolynomial.coeff_mul]
  refine totalDegree_finset_sum_le' _ _ _ fun ab _ => ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add (coeff_totalDegree_le_coeffDeg p ab.1) (coeff_totalDegree_le_coeffDeg q ab.2))

theorem coeffDeg_sum {K : Type*} [CommRing K] {σ τ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ (MvPolynomial τ K)) (B : ℕ)
    (hf : ∀ i ∈ s, coeffDeg (f i) ≤ B) :
    coeffDeg (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction with
  | empty => simp [coeffDeg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (coeffDeg_add _ _).trans
      (max_le (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi)))

theorem coeffDeg_prod {K : Type*} [CommRing K] {σ τ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ (MvPolynomial τ K)) (d : ι → ℕ)
    (hf : ∀ i ∈ s, coeffDeg (f i) ≤ d i) :
    coeffDeg (∏ i ∈ s, f i) ≤ ∑ i ∈ s, d i := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    have h1 : (1 : MvPolynomial σ (MvPolynomial τ K)) = C 1 := rfl
    rw [h1]
    exact (coeffDeg_C (1 : MvPolynomial τ K)).trans (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (coeffDeg_mul _ _).trans
      (Nat.add_le_add (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi)))

/-- Map of a ring homomorphism never increases `totalDegree`. -/
theorem totalDegree_map_le' {R S : Type*} [CommRing R] [CommRing S] {σ : Type*}
    (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have hne : (MvPolynomial.map f p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_map] at hne
  have hp : p.coeff m ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hp)

/-- Evaluate a two-block polynomial `p ∈ (K[τ])[σ]` at `(x : σ → K, y : τ → K)`. -/
def evalTwo {K : Type*} [CommRing K] {σ τ : Type*}
    (x : σ → K) (y : τ → K) (p : MvPolynomial σ (MvPolynomial τ K)) : K :=
  MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval y) p)

theorem evalTwo_isRingHom {K : Type*} [CommRing K] {σ τ : Type*} (x : σ → K) (y : τ → K) :
    evalTwo x y = ((MvPolynomial.eval x).comp (MvPolynomial.map (MvPolynomial.eval y))) := rfl

/-- **Two-block Schwartz-Zippel** over `S^n₁ × T^n₂` for `p : MvPolynomial (Fin n₁) (MvPolynomial (Fin n₂) K)`. -/
theorem schwartz_zippel_two_block {K : Type} [Field K] {n₁ n₂ : ℕ}
    (p : MvPolynomial (Fin n₁) (MvPolynomial (Fin n₂) K)) (d₁ d₂ : ℕ)
    (h1 : p.totalDegree ≤ d₁) (h2 : coeffDeg p ≤ d₂) (hp : p ≠ 0)
    (S T : Finset K) (hS : S.Nonempty) (hT : T.Nonempty) :
    (((Fintype.piFinset (fun _ : Fin n₁ => S) ×ˢ Fintype.piFinset (fun _ : Fin n₂ => T)).filter
        (fun xy => evalTwo xy.1 xy.2 p = 0)).card : NNRat) /
      ((S.card : NNRat) ^ n₁ * (T.card : NNRat) ^ n₂) ≤
      (d₁ : NNRat) / (S.card : NNRat) + (d₂ : NNRat) / (T.card : NNRat) := by
  obtain ⟨m, hm⟩ : ∃ m : Fin n₁ →₀ ℕ, p.coeff m ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hp
    apply MvPolynomial.ext
    intro m
    exact hall m
  set c := p.coeff m
  have hc_deg : c.totalDegree ≤ d₂ := (coeff_totalDegree_le_coeffDeg p m).trans h2
  set boxS := Fintype.piFinset (fun _ : Fin n₁ => S)
  set boxT := Fintype.piFinset (fun _ : Fin n₂ => T)
  have hcardS : (boxS.card : NNRat) = (S.card : NNRat) ^ n₁ := by
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
  have hcardT : (boxT.card : NNRat) = (T.card : NNRat) ^ n₂ := by
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
  have hSpos : (0 : NNRat) < S.card := by exact_mod_cast hS.card_pos
  have hTpos : (0 : NNRat) < T.card := by exact_mod_cast hT.card_pos
  set cs : NNRat := (S.card : NNRat) ^ n₁
  set ct : NNRat := (T.card : NNRat) ^ n₂
  have hSbox_pos : (0 : NNRat) < cs := pow_pos hSpos _
  have hTbox_pos : (0 : NNRat) < ct := pow_pos hTpos _
  have hSZ_T : ((boxT.filter (fun y => eval y c = 0)).card : NNRat) / ct ≤
      (d₂ : NNRat) / (T.card : NNRat) := by
    have hraw := MvPolynomial.schwartz_zippel_totalDegree hm T
    exact hraw.trans (div_le_div_of_nonneg_right (by exact_mod_cast hc_deg) (by positivity))
  have hslice : ((boxS ×ˢ boxT).filter (fun xy => evalTwo xy.1 xy.2 p = 0)).card =
      ∑ y ∈ boxT, (boxS.filter (fun x => evalTwo x y p = 0)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
  set r1 : NNRat := (d₁ : NNRat) / (S.card : NNRat)
  have hy_bound : ∀ y ∈ boxT,
      ((boxS.filter (fun x => evalTwo x y p = 0)).card : NNRat) ≤
      (if eval y c = 0 then cs else 0) + r1 * cs := by
    intro y _
    by_cases hy0 : eval y c = 0
    · simp only [hy0, ↓reduceIte]
      have hle : ((boxS.filter (fun x => evalTwo x y p = 0)).card : NNRat) ≤ cs := by
        rw [← hcardS]
        exact_mod_cast Finset.card_filter_le boxS _
      exact le_add_of_le_of_nonneg hle (by positivity)
    · simp only [hy0, ↓reduceIte, zero_add]
      set py : MvPolynomial (Fin n₁) K := MvPolynomial.map (eval y) p
      have hpy_nz : py ≠ 0 := by
        intro h0
        have hc0 : py.coeff m = 0 := by simp [h0]
        rw [MvPolynomial.coeff_map] at hc0
        exact hy0 hc0
      have hpy_deg : py.totalDegree ≤ d₁ := (totalDegree_map_le' _ _).trans h1
      have hraw := MvPolynomial.schwartz_zippel_totalDegree hpy_nz S
      have hle : ((boxS.filter (fun x => eval x py = 0)).card : NNRat) / cs ≤ r1 :=
        hraw.trans (div_le_div_of_nonneg_right (by exact_mod_cast hpy_deg) (by positivity))
      exact (div_le_iff₀ hSbox_pos).mp hle
  have hsum_le : (((boxS ×ˢ boxT).filter (fun xy => evalTwo xy.1 xy.2 p = 0)).card : NNRat) ≤
      ((boxT.filter (fun y => eval y c = 0)).card : NNRat) * cs + ct * (r1 * cs) := by
    rw [hslice, Nat.cast_sum]
    calc ∑ y ∈ boxT, ((boxS.filter (fun x => evalTwo x y p = 0)).card : NNRat)
        ≤ ∑ y ∈ boxT, ((if eval y c = 0 then cs else 0) + r1 * cs) :=
          Finset.sum_le_sum hy_bound
      _ = (∑ y ∈ boxT, if eval y c = 0 then cs else 0) + (∑ _y ∈ boxT, r1 * cs) :=
          Finset.sum_add_distrib
      _ = ((boxT.filter (fun y => eval y c = 0)).card : NNRat) * cs + ct * (r1 * cs) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              Finset.sum_const, nsmul_eq_mul, hcardT]
  exact two_block_nnrat_arith _ _ cs ct r1 ((d₂ : NNRat) / (T.card : NNRat))
    hSbox_pos hTbox_pos hsum_le hSZ_T

/-! ## 3. Determinant two-block degree bounds (top-K columns + row-sum) -/

theorem sum_subset_le_compl_bottom {n : ℕ} (colDeg : Fin n → ℕ) (B : Finset (Fin n)) (thresh : ℕ)
    (hlo : ∀ j ∈ B, colDeg j ≤ thresh) (hhi : ∀ j ∉ B, thresh ≤ colDeg j)
    (s : Finset (Fin n)) (hs : s.card = n - B.card) :
    ∑ j ∈ s, colDeg j ≤ ∑ j ∈ Bᶜ, colDeg j := by
  have hsc_card : sᶜ.card = B.card := by
    have := Finset.card_compl s
    rw [Fintype.card_fin] at this
    have hB : B.card ≤ n := by simpa using Finset.card_le_univ B
    omega
  have hdiff_card : (B \ sᶜ).card = (sᶜ \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter B sᶜ
    have h2 := Finset.card_sdiff_add_card_inter sᶜ B
    rw [Finset.inter_comm] at h2
    omega
  have hB_le_sc : ∑ j ∈ B, colDeg j ≤ ∑ j ∈ sᶜ, colDeg j := by
    have h1 : ∑ j ∈ B \ sᶜ, colDeg j + ∑ j ∈ B ∩ sᶜ, colDeg j = ∑ j ∈ B, colDeg j := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B sᶜ), Finset.sdiff_union_inter]
    have h2 : ∑ j ∈ sᶜ \ B, colDeg j + ∑ j ∈ sᶜ ∩ B, colDeg j = ∑ j ∈ sᶜ, colDeg j := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter sᶜ B), Finset.sdiff_union_inter]
    rw [Finset.inter_comm sᶜ B] at h2
    have hlo_sum : ∑ j ∈ B \ sᶜ, colDeg j ≤ (B \ sᶜ).card * thresh := by
      calc ∑ j ∈ B \ sᶜ, colDeg j ≤ ∑ _j ∈ B \ sᶜ, thresh :=
            Finset.sum_le_sum fun j hj => hlo j (Finset.mem_sdiff.mp hj).1
        _ = (B \ sᶜ).card * thresh := by simp
    have hhi_sum : (sᶜ \ B).card * thresh ≤ ∑ j ∈ sᶜ \ B, colDeg j := by
      calc (sᶜ \ B).card * thresh = ∑ _j ∈ sᶜ \ B, thresh := by simp
        _ ≤ ∑ j ∈ sᶜ \ B, colDeg j :=
            Finset.sum_le_sum fun j hj => hhi j (Finset.mem_sdiff.mp hj).2
    rw [hdiff_card] at hlo_sum
    omega
  have htot1 : ∑ j ∈ s, colDeg j + ∑ j ∈ sᶜ, colDeg j = ∑ j : Fin n, colDeg j :=
    Finset.sum_add_sum_compl s colDeg
  have htot2 : ∑ j ∈ B, colDeg j + ∑ j ∈ Bᶜ, colDeg j = ∑ j : Fin n, colDeg j :=
    Finset.sum_add_sum_compl B colDeg
  omega

theorem det_totalDegree_le_topK {R : Type*} [CommRing R] {σ : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R))
    (rowActive : Fin n → Bool) (colDeg : Fin n → ℕ)
    (B : Finset (Fin n)) (thresh : ℕ)
    (hact : (Finset.univ.filter (fun i => rowActive i = true)).card = n - B.card)
    (hlo : ∀ j ∈ B, colDeg j ≤ thresh) (hhi : ∀ j ∉ B, thresh ≤ colDeg j)
    (hM0 : ∀ i j, rowActive i = false → (M i j).totalDegree = 0)
    (hM1 : ∀ i j, rowActive i = true → (M i j).totalDegree ≤ colDeg j) :
    M.det.totalDegree ≤ ∑ j ∈ Bᶜ, colDeg j := by
  rw [Matrix.det_apply]
  refine totalDegree_finset_sum_le' _ _ _ fun π _ => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  set s := Finset.univ.filter (fun j : Fin n => rowActive (π j) = true)
  have hs_card : s.card = n - B.card := by
    rw [← hact]
    refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
    · intro j hj; simpa [s] using hj
    · intro j₁ _ j₂ _ h; exact π.injective h
    · intro i hi
      refine ⟨π.symm i, ?_, π.apply_symm_apply i⟩
      simpa [s] using hi
  have hprod : (∏ j : Fin n, M (π j) j).totalDegree ≤
      ∑ j : Fin n, if rowActive (π j) = true then colDeg j else 0 := by
    refine totalDegree_finset_prod_le' _ _ _ fun j _ => ?_
    split_ifs with h
    · exact hM1 (π j) j h
    · have hf : rowActive (π j) = false := by cases hc : rowActive (π j) <;> simp_all
      rw [hM0 (π j) j hf]
  refine hprod.trans ?_
  rw [← Finset.sum_filter]
  exact sum_subset_le_compl_bottom colDeg B thresh hlo hhi s hs_card

theorem det_coeffDeg_le_rows {K : Type*} [CommRing K] {σ τ : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ (MvPolynomial τ K)))
    (rowDeg : Fin n → ℕ)
    (hM : ∀ i j, coeffDeg (M i j) ≤ rowDeg i) :
    coeffDeg M.det ≤ ∑ i : Fin n, rowDeg i := by
  rw [Matrix.det_apply]
  refine coeffDeg_sum _ _ _ fun π _ => ?_
  refine (coeffDeg_smul_int _ _).trans ?_
  have hprod := coeffDeg_prod Finset.univ (fun j : Fin n => M (π j) j) (fun j => rowDeg (π j))
    (fun j _ => hM (π j) j)
  exact hprod.trans_eq (Equiv.sum_comp π rowDeg)

/-! ## 4. Fast `ZMod P` matrix-inverse certificate checker -/

theorem det_ne_zero_of_nat_inv {P n : ℕ} [Fact (Nat.Prime P)]
    (A B : Fin n → Fin n → ℕ)
    (hAB : ∀ i j : Fin n, (∑ k : Fin n, A i k * B k j) % P = if i = j then 1 else 0) :
    (Matrix.of fun i j : Fin n => (A i j : ZMod P)).det ≠ 0 := by
  set MA : Matrix (Fin n) (Fin n) (ZMod P) := Matrix.of fun i j => (A i j : ZMod P)
  set MB : Matrix (Fin n) (Fin n) (ZMod P) := Matrix.of fun i j => (B i j : ZMod P)
  have hmul : MA * MB = 1 := by
    ext i j
    simp only [MA, MB, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hnat : (∑ k : Fin n, (A i k : ZMod P) * (B k j : ZMod P)) =
        (((∑ k : Fin n, A i k * B k j) % P : ℕ) : ZMod P) := by
      rw [ZMod.natCast_mod, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [Nat.cast_mul]
    rw [hnat, hAB i j]
    split_ifs <;> simp
  intro hd
  have h1 : (MA * MB).det = 1 := by rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul, hd, zero_mul] at h1
  exact zero_ne_one h1

def dotModG (P : ℕ) (a b : List ℕ) : ℕ :=
  (List.zipWith (· * ·) a b).foldl (fun acc x => (acc + x) % P) 0

theorem foldl_add_mod (P : ℕ) : ∀ (xs : List ℕ) (acc : ℕ),
    xs.foldl (fun a x => (a + x) % P) acc % P = (acc + xs.sum) % P
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.sum_cons]
    rw [foldl_add_mod P xs, Nat.mod_add_mod, Nat.add_assoc]

theorem list_sum_zipWith_eq_fin_sum : ∀ (n : ℕ) (a b : List ℕ),
    a.length = n → b.length = n →
    (List.zipWith (· * ·) a b).sum = ∑ k : Fin n, a.getD k.val 0 * b.getD k.val 0
  | 0, [], [], _, _ => by simp
  | 0, _ :: _, _, h, _ => by simp at h
  | 0, _, _ :: _, _, h => by simp at h
  | n + 1, x :: xs, y :: ys, hx, hy => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
    simp only [List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
    change x * y + (List.zipWith (· * ·) xs ys).sum =
      x * y + ∑ k : Fin n, xs.getD k.val 0 * ys.getD k.val 0
    rw [list_sum_zipWith_eq_fin_sum n xs ys hx hy]
  | n + 1, [], _, hx, _ => by simp at hx
  | n + 1, _, [], _, hy => by simp at hy

theorem det_ne_zero_of_list_inv {P n : ℕ} [Fact (Nat.Prime P)]
    (A BT : List (List ℕ))
    (hA : ∀ i : Fin n, (A.getD i.val []).length = n)
    (hBT : ∀ j : Fin n, (BT.getD j.val []).length = n)
    (hok : (List.range n).all (fun i =>
      (List.range n).all (fun j =>
        dotModG P (A.getD i []) (BT.getD j []) == if i == j then 1 else 0)) = true) :
    (Matrix.of fun i j : Fin n => (((A.getD i.val []).getD j.val 0 : ℕ) : ZMod P)).det ≠ 0 := by
  have hPgt : 1 < P := (Fact.out : Nat.Prime P).one_lt
  apply det_ne_zero_of_nat_inv
    (fun i k : Fin n => (A.getD i.val []).getD k.val 0)
    (fun k j : Fin n => (BT.getD j.val []).getD k.val 0)
  intro i j
  rw [List.all_eq_true] at hok
  have hi := hok i.val (List.mem_range.mpr i.isLt)
  rw [List.all_eq_true] at hi
  have hij := hi j.val (List.mem_range.mpr j.isLt)
  simp only [beq_iff_eq] at hij
  have hdot := foldl_add_mod P (List.zipWith (· * ·) (A.getD i.val []) (BT.getD j.val [])) 0
  rw [zero_add, list_sum_zipWith_eq_fin_sum n _ _ (hA i) (hBT j)] at hdot
  change dotModG P (A.getD i.val []) (BT.getD j.val []) % P = _ at hdot
  rw [← hdot, hij]
  by_cases h : i = j
  · subst h; simp [Nat.mod_eq_of_lt hPgt]
  · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    simp [h, hne]

/-! ## 5. Exact 4-coset embedding-to-product bound (`4^k` fibres per coset tuple) -/

def coset4Tuple {k m : ℕ} (q : Fin k ↪ Fin (4 * m)) : Fin k → Fin m :=
  fun i => ⟨(q i).val / 4, by have := (q i).isLt; omega⟩

theorem coset4_emb_card_le {k m : ℕ} (E : (Fin k → Fin m) → Prop) :
    ((Finset.univ.filter (fun q : Fin k ↪ Fin (4 * m) => E (coset4Tuple q))).card : ℕ) ≤
      4 ^ k * (Finset.univ.filter E).card := by
  let f : (Fin k ↪ Fin (4 * m)) → (Fin k → Fin m) × (Fin k → Fin 4) :=
    fun q => (coset4Tuple q, fun i => ⟨(q i).val % 4, Nat.mod_lt _ (by decide)⟩)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext i
    have hd : (q₁ i).val / 4 = (q₂ i).val / 4 := congrArg Fin.val (congrFun h1 i)
    have hm : (q₁ i).val % 4 = (q₂ i).val % 4 := congrArg Fin.val (congrFun h2 i)
    omega
  have hsub : (Finset.univ.filter (fun q : Fin k ↪ Fin (4 * m) => E (coset4Tuple q))).image f ⊆
      (Finset.univ.filter E) ×ˢ (Finset.univ : Finset (Fin k → Fin 4)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hE : E (coset4Tuple q) := (Finset.mem_filter.mp hq).2
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, Finset.mem_univ _⟩
  calc (Finset.univ.filter (fun q : Fin k ↪ Fin (4 * m) => E (coset4Tuple q))).card
      = ((Finset.univ.filter (fun q : Fin k ↪ Fin (4 * m) => E (coset4Tuple q))).image f).card :=
        (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ ((Finset.univ.filter E) ×ˢ (Finset.univ : Finset (Fin k → Fin 4))).card :=
        Finset.card_le_card hsub
    _ = (Finset.univ.filter E).card * Fintype.card (Fin k → Fin 4) := by
        rw [Finset.card_product, Finset.card_univ]
    _ = 4 ^ k * (Finset.univ.filter E).card := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]

end AspisG34.RankGeneric
end
