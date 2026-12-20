import Geom.LineBasis

/-!
# Concrete V2 stereographic circle basis, parity functional, and first-fold inverse

This module builds the stereographically cleared circle basis `circleBasis K` (degree `≤ 1024`),
the alternating even-coefficient parity map `parityMap K`, and the exact first-fold four-point
inverse `inv₀Equiv` (`fold.rs:15-39`, `f5w24_one_tx.rs:84-90,118-125`), and proves `circleBasis_inj`,
`circleBasis_spans`, `parityMap_circleBasis`, and `circleBasis_localEval`.
-/

open Polynomial Finset
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Sound.Geom

open V2.Sound (M)
open V2.Sound.IOP

/-! ### Part 5: Stereographic homogenization, `circleBasis`, and `parityMap` -/

/-- Degree-`d` Möbius homogenization `∑_{k=0}^d P.coeff k * (1 - X)^k * (1 + X)^(d - k)`. -/
def homog {K : Type} [Field K] (d : ℕ) (P : K[X]) : K[X] :=
  ∑ k ∈ range (d + 1), C (P.coeff k) * (1 - X) ^ k * (1 + X) ^ (d - k)

theorem homog_add {K : Type} [Field K] (d : ℕ) (P Q : K[X]) :
    homog d (P + Q) = homog d P + homog d Q := by
  unfold homog
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_add, map_add]; ring

theorem homog_C_mul {K : Type} [Field K] (d : ℕ) (a : K) (P : K[X]) :
    homog d (C a * P) = C a * homog d P := by
  unfold homog
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, map_mul]; ring

theorem homog_zero {K : Type} [Field K] (d : ℕ) : homog d (0 : K[X]) = 0 := by
  simp [homog]

theorem homog_sum {K : Type} [Field K] {ι : Type} (s : Finset ι) (d : ℕ) (f : ι → K[X]) :
    homog d (∑ i ∈ s, f i) = ∑ i ∈ s, homog d (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [homog_zero]
  | insert a s ha ih => rw [sum_insert ha, homog_add, ih, sum_insert ha]

theorem homog_monomial {K : Type} [Field K] {d k : ℕ} (hk : k ≤ d) (a : K) :
    homog d (C a * X ^ k) = C a * (1 - X) ^ k * (1 + X) ^ (d - k) := by
  unfold homog
  rw [Finset.sum_eq_single k]
  · simp [coeff_C_mul]
  · intro m _ hm
    rw [coeff_C_mul, coeff_X_pow]
    simp [hm]
  · intro h; exact (h (mem_range.mpr (by omega))).elim

theorem homog_X_pow {K : Type} [Field K] {d k : ℕ} (hk : k ≤ d) :
    homog d (X ^ k : K[X]) = (1 - X) ^ k * (1 + X) ^ (d - k) := by
  have h := homog_monomial (K := K) hk 1
  simpa using h

theorem homog_one {K : Type} [Field K] (d : ℕ) : homog d (1 : K[X]) = (1 + X) ^ d := by
  simpa using homog_X_pow (K := K) (d := d) (k := 0) (Nat.zero_le d)

theorem homog_natDegree {K : Type} [Field K] (d : ℕ) (P : K[X]) :
    (homog d P).natDegree ≤ d := by
  unfold homog
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h1 : ((1 - X : K[X]) ^ k).natDegree ≤ k :=
    (natDegree_pow_le).trans (by
      have : (1 - X : K[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      have := Nat.mul_le_mul_left k this
      omega)
  have h2 : ((1 + X : K[X]) ^ (d - k)).natDegree ≤ d - k :=
    (natDegree_pow_le).trans (by
      have : (1 + X : K[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
      have := Nat.mul_le_mul_left (d - k) this
      omega)
  have h3 : (C (P.coeff k) * (1 - X) ^ k).natDegree ≤ k :=
    (natDegree_C_mul_le _ _).trans h1
  exact natDegree_mul_le.trans ((Nat.add_le_add h3 h2).trans (by omega))

theorem homog_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) (d : ℕ) (P : K₁[X]) :
    (homog d P).map f = homog d (P.map f) := by
  unfold homog
  rw [Polynomial.map_sum]
  refine sum_congr rfl fun k _ => ?_
  simp [coeff_map]

private theorem poly_as_sum {K : Type} [Field K] {d : ℕ} (P : K[X]) (hP : P.natDegree ≤ d) :
    P = ∑ i ∈ range (d + 1), C (P.coeff i) * X ^ i := by
  conv_lhs => rw [P.as_sum_range' (d + 1) (Nat.lt_succ_of_le hP)]
  refine sum_congr rfl fun i _ => C_mul_X_pow_eq_monomial.symm

theorem homog_mul {K : Type} [Field K] {d₁ d₂ : ℕ} {P Q : K[X]}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    homog (d₁ + d₂) (P * Q) = homog d₁ P * homog d₂ Q := by
  have hP_sum := poly_as_sum P hP
  have hQ_sum := poly_as_sum Q hQ
  conv_lhs => rw [hP_sum, hQ_sum, Finset.sum_mul]
  rw [homog_sum]
  conv_rhs => rw [hP_sum, hQ_sum, homog_sum, homog_sum, Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, homog_sum, Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hmul : C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j) =
      C (P.coeff i * Q.coeff j) * X ^ (i + j) := by
    rw [map_mul, pow_add]; ring
  rw [hmul, homog_monomial (by omega : i + j ≤ d₁ + d₂),
    homog_monomial hi', homog_monomial hj', map_mul, pow_add,
    show d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) by omega, pow_add]
  ring

theorem homog_pow {K : Type} [Field K] {d : ℕ} {P : K[X]} (hP : P.natDegree ≤ d) (k : ℕ) :
    homog (k * d) (P ^ k) = (homog d P) ^ k := by
  induction k with
  | zero => simp [homog_one]
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ, homog_mul (natDegree_pow_le.trans (Nat.mul_le_mul_left k hP)) hP,
      ih, pow_succ]

theorem homog_invol {K : Type} [Field K] {d : ℕ} {P : K[X]} (hP : P.natDegree ≤ d) :
    homog d (homog d P) = C ((2 : K) ^ d) * P := by
  have hP_sum := poly_as_sum P hP
  have h1m : homog 1 (1 - X : K[X]) = C 2 * X := by
    simp [homog, Finset.sum_range_succ, coeff_one, coeff_X, map_ofNat]
    ring
  have h1p : homog 1 (1 + X : K[X]) = C 2 := by
    simp [homog, Finset.sum_range_succ, coeff_one, coeff_X, map_ofNat]
    ring
  have hd1m : (1 - X : K[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hd1p : (1 + X : K[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  conv_lhs => rw [hP_sum, homog_sum, homog_sum]
  conv_rhs => rw [hP_sum, Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [homog_monomial hkd, mul_assoc, homog_C_mul]
  have hdk1 : ((1 - X : K[X]) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by have := Nat.mul_le_mul_left k hd1m; omega)
  have hdk2 : ((1 + X : K[X]) ^ (d - k)).natDegree ≤ d - k :=
    natDegree_pow_le.trans (by have := Nat.mul_le_mul_left (d - k) hd1p; omega)
  have hmul := homog_mul (K := K) (d₁ := k) (d₂ := d - k) hdk1 hdk2
  rw [show k + (d - k) = d by omega] at hmul
  have hpow1 := homog_pow hd1m k
  rw [mul_one] at hpow1
  have hpow2 := homog_pow hd1p (d - k)
  rw [mul_one] at hpow2
  rw [hmul, hpow1, hpow2, h1m, h1p, mul_pow, ← map_pow, ← map_pow]
  have hpow : (C (2 : K) ^ k) * (C (2 : K) ^ (d - k)) = C ((2 : K) ^ d) := by
    rw [← pow_add, show k + (d - k) = d by omega, map_pow]
  calc C (P.coeff k) * (C (2 ^ k) * X ^ k * C (2 ^ (d - k)))
      = C (P.coeff k) * ((C (2 : K) ^ k * C (2 : K) ^ (d - k)) * X ^ k) := by
        simp only [map_pow]; ring
    _ = C (2 ^ d) * (C (P.coeff k) * X ^ k) := by rw [hpow]; ring

/-- Homogenized polynomial in `U = T^2` for `f(2 x^2 - 1)` with `deg f ≤ 255`. -/
def homog255U (K : Type) [Field K] (f : K[X]) : K[X] :=
  ∑ k ∈ range 256, C (f.coeff k) * (1 - C 6 * X + X ^ 2) ^ k * ((1 + X) ^ 2) ^ (255 - k)

theorem homog255U_eq_homog {K : Type} [Field K] {f : K[X]} (hf : f.natDegree ≤ 255) :
    homog255U K f = homog 510 (f.comp (C 2 * X ^ 2 - 1)) := by
  have hf_sum := poly_as_sum f hf
  have hd2 : (C 2 * X ^ 2 - 1 : K[X]).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have h2x : homog 2 (C 2 * X ^ 2 - 1 : K[X]) = 1 - C 6 * X + X ^ 2 := by
    simp [homog, Finset.sum_range_succ, coeff_X_pow, coeff_one, map_ofNat]
    ring
  conv_rhs => rw [hf_sum, Polynomial.sum_comp, homog_sum]
  unfold homog255U
  refine sum_congr rfl fun k hk => ?_
  have hk255 : k ≤ 255 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Polynomial.mul_comp, C_comp, Polynomial.pow_comp, X_comp, homog_C_mul]
  have hdegk : ((C 2 * X ^ 2 - 1 : K[X]) ^ k).natDegree ≤ k * 2 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left k hd2)
  have hm := homog_mul (K := K) (d₁ := k * 2) (d₂ := (255 - k) * 2) hdegk (by simp : (1 : K[X]).natDegree ≤ _)
  rw [show k * 2 + (255 - k) * 2 = 510 by omega, mul_one] at hm
  rw [hm, homog_pow hd2 k, h2x, homog_one, mul_comm (255 - k) 2, pow_mul, mul_assoc]

attribute [local irreducible] homog

theorem homog255U_natDegree {K : Type} [Field K] (f : K[X]) :
    (homog255U K f).natDegree ≤ 510 := by
  unfold homog255U
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hkd : k ≤ 255 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h1 : ((1 - C 6 * X + X ^ 2 : K[X]) ^ k).natDegree ≤ 2 * k := by
    refine natDegree_pow_le.trans ?_
    have hdeg : (1 - C 6 * X + X ^ 2 : K[X]).natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    have := Nat.mul_le_mul_left k hdeg
    omega
  have h2 : (((1 + X : K[X]) ^ 2) ^ (255 - k)).natDegree ≤ 2 * (255 - k) := by
    rw [← pow_mul]
    refine natDegree_pow_le.trans ?_
    have hdeg : (1 + X : K[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have := Nat.mul_le_mul_left (2 * (255 - k)) hdeg
    omega
  have h3 : (C (f.coeff k) * (1 - C 6 * X + X ^ 2) ^ k).natDegree ≤ 2 * k :=
    (natDegree_C_mul_le _ _).trans h1
  exact natDegree_mul_le.trans ((Nat.add_le_add h3 h2).trans (by omega))

theorem homog255U_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (φ : K₁ →+* K₂) (f : K₁[X]) :
    (homog255U K₁ f).map φ = homog255U K₂ (f.map φ) := by
  unfold homog255U
  rw [Polynomial.map_sum]
  refine sum_congr rfl fun k _ => ?_
  simp [coeff_map, map_ofNat]

theorem homog255U_add {K : Type} [Field K] (f g : K[X]) :
    homog255U K (f + g) = homog255U K f + homog255U K g := by
  unfold homog255U
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_add, map_add]; ring

theorem homog255U_smul {K : Type} [Field K] (r : K) (f : K[X]) :
    homog255U K (r • f) = C r * homog255U K f := by
  unfold homog255U
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_smul, smul_eq_mul, map_mul]; ring

theorem homog255U_eval {K : Type} [Field K] {f : K[X]} (hf : f.natDegree ≤ 255)
    {t : K} (ht : 1 + t ^ 2 ≠ 0) :
    (homog255U K f).eval (t ^ 2) =
      (1 + t ^ 2) ^ 510 * f.eval (2 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - 1) := by
  have hfrac : 2 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - 1 =
      (1 - 6 * t ^ 2 + (t ^ 2) ^ 2) / (1 + t ^ 2) ^ 2 := by
    field_simp [ht]; ring
  rw [hfrac]
  unfold homog255U
  rw [eval_finsetSum, f.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk255 : k ≤ 255 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X, eval_one]
  rw [div_pow]
  have h510 : (1 + t ^ 2) ^ 510 = ((1 + t ^ 2) ^ 2) ^ k * ((1 + t ^ 2) ^ 2) ^ (255 - k) := by
    rw [← pow_add, show k + (255 - k) = 255 by omega, ← pow_mul]
  have hden : ((1 + t ^ 2) ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ht)
  rw [h510]
  field_simp [hden]

/-- The four stereographic circle lane polynomials in `T`:
`[(1+T^2)^2, 2T(1+T^2), (1-T^2)(1+T^2), 2T(1-T^2)]`. -/
def circleLane (K : Type) [Field K] (b : Lane) : K[X] :=
  if b.val = 0 then (1 + X ^ 2) ^ 2
  else if b.val = 1 then C 2 * X * (1 + X ^ 2)
  else if b.val = 2 then (1 - X ^ 2) * (1 + X ^ 2)
  else C 2 * X * (1 - X ^ 2)

theorem circleLane_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (φ : K₁ →+* K₂) (b : Lane) :
    (circleLane K₁ b).map φ = circleLane K₂ b := by
  rcases b with ⟨b, hb⟩
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp [circleLane, map_ofNat]

theorem circleLane_natDegree {K : Type} [Field K] (b : Lane) :
    (circleLane K b).natDegree ≤ 4 := by
  have hd1p : (1 + X ^ 2 : K[X]).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have hd1m : (1 - X ^ 2 : K[X]).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  rcases b with ⟨b, hb⟩
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp only [circleLane, ↓reduceIte]; exact natDegree_pow_le.trans (by omega)
  · simp only [circleLane, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    exact natDegree_mul_le.trans (Nat.add_le_add ((natDegree_C_mul_le _ _).trans (by simp)) hd1p)
  · simp only [circleLane, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact natDegree_mul_le.trans (Nat.add_le_add hd1m hd1p)
  · simp only [circleLane, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    exact natDegree_mul_le.trans (Nat.add_le_add ((natDegree_C_mul_le _ _).trans (by simp)) hd1m)

/-- Concrete V2 circle basis (`1024` basis elements, degree `≤ 1024`). -/
def circleBasis (K : Type) [Field K] : Basis IOP.Row K :=
  ⟨{ toFun := fun c =>
       ∑ b : Lane, circleLane K b *
         (homog255U K ((lineBasis K).poly (fun m => c (m, b)))).comp (X ^ 2)
     map_add' := fun x y => by
       rw [← sum_add_distrib]
       refine sum_congr rfl fun b _ => ?_
       have h : (fun m => (x + y) (m, b)) = (fun m => x (m, b)) + (fun m => y (m, b)) := rfl
       rw [h, map_add, homog255U_add, Polynomial.add_comp, mul_add]
     map_smul' := fun r x => by
       rw [smul_sum]
       refine sum_congr rfl fun b _ => ?_
       have h : (fun m => (r • x) (m, b)) = r • (fun m => x (m, b)) := rfl
       rw [h, map_smul, homog255U_smul, Polynomial.mul_comp, C_comp, RingHom.id_apply, smul_eq_C_mul]
       ring }⟩

theorem circleBasis_apply (K : Type) [Field K] (c : IOP.Row → K) :
    (circleBasis K).poly c =
      ∑ b : Lane, circleLane K b *
        (homog255U K ((lineBasis K).poly (fun m => c (m, b)))).comp (X ^ 2) := rfl

attribute [local irreducible] homog255U

theorem circleBasis_natDegree {K : Type} [Field K] (c : IOP.Row → K) :
    ((circleBasis K).poly c).natDegree ≤ 1024 := by
  rw [circleBasis_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  have h1 := circleLane_natDegree (K := K) b
  have h2 : ((homog255U K ((lineBasis K).poly (fun m => c (m, b)))).comp (X ^ 2)).natDegree ≤ 1020 := by
    rw [natDegree_comp, natDegree_X_pow]
    have := homog255U_natDegree ((lineBasis K).poly (fun m => c (m, b)))
    omega
  exact natDegree_mul_le.trans (by omega)

theorem circleBasis_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (φ : K₁ →+* K₂) (c : IOP.Row → K₁) :
    ((circleBasis K₁).poly c).map φ = (circleBasis K₂).poly (fun r => φ (c r)) := by
  rw [circleBasis_apply, circleBasis_apply, Polynomial.map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Polynomial.map_mul, circleLane_map, Polynomial.map_comp, Polynomial.map_pow, map_X,
    homog255U_map, lineBasis_map]

/-- Even/odd decomposition of `circleBasis` in `U = T^2`. -/
theorem circleBasis_evenOdd {K : Type} [Field K] (c : IOP.Row → K) :
    let U := fun b : Lane => homog255U K ((lineBasis K).poly (fun m => c (m, b)))
    (circleBasis K).poly c =
      ((1 + X) * ((1 + X) * U 0 + (1 - X) * U 2)).comp (X ^ 2) +
      X * (C 2 * ((1 + X) * U 1 + (1 - X) * U 3)).comp (X ^ 2) := by
  intro U
  rw [circleBasis_apply, Fin.sum_univ_four]
  simp only [circleLane, Fin.val_zero, Fin.val_one, show (2 : Lane).val = 2 from rfl,
    show (3 : Lane).val = 3 from rfl, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Polynomial.mul_comp, Polynomial.add_comp,
    Polynomial.sub_comp, Polynomial.one_comp, X_comp, C_comp]
  ring

theorem circleBasis_eval {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (c : IOP.Row → K)
    {t : K} (ht : 1 + t ^ 2 ≠ 0) :
    let x := (1 - t ^ 2) / (1 + t ^ 2)
    let y := (2 * t) / (1 + t ^ 2)
    let h := fun b : Lane => ((lineBasis K).poly (fun m => c (m, b))).eval (2 * x ^ 2 - 1)
    ((circleBasis K).poly c).eval t = (1 + t ^ 2) ^ 512 * (h 0 + y * h 1 + x * h 2 + x * y * h 3) := by
  intro x y h
  rw [circleBasis_apply, eval_finsetSum, Fin.sum_univ_four]
  have hev (b : Lane) :
      ((homog255U K ((lineBasis K).poly (fun m => c (m, b)))).comp (X ^ 2)).eval t =
        (1 + t ^ 2) ^ 510 * h b := by
    rw [eval_comp, eval_pow, eval_X]
    exact homog255U_eval (lineBasis_degree h2 _) ht
  simp only [eval_mul, hev, circleLane, Fin.val_zero, Fin.val_one,
    show (2 : Lane).val = 2 from rfl, show (3 : Lane).val = 3 from rfl,
    show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
    ↓reduceIte, eval_pow, eval_add, eval_sub, eval_C, eval_X, eval_one]
  dsimp only [x, y]
  have h512 : (1 + t ^ 2) ^ 512 = (1 + t ^ 2) ^ 2 * (1 + t ^ 2) ^ 510 := by
    rw [← pow_add]
  rw [h512]
  generalize (1 + t ^ 2) ^ 510 = D
  field_simp [ht]

/-- Alternating even-coefficient parity functional `∑_{m=0}^{512} (-1)^m P.coeff (2*m)`. -/
def parityMap (K : Type) [Field K] : K[X] →ₗ[K] K where
  toFun P := ∑ m ∈ range 513, (-1 : K) ^ m * P.coeff (2 * m)
  map_add' P Q := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m _ => by rw [coeff_add, mul_add]
  map_smul' c P := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_congr rfl fun m _ => by rw [coeff_smul, smul_eq_mul]; ring

theorem parityMap_apply (K : Type) [Field K] (P : K[X]) :
    parityMap K P = ∑ m ∈ range 513, (-1 : K) ^ m * P.coeff (2 * m) := by
  simp only [parityMap, LinearMap.coe_mk, AddHom.coe_mk]

private theorem coeff_comp_X_sq_even {K : Type} [Field K] (Q : K[X]) (m : ℕ) :
    (Q.comp (X ^ 2)).coeff (2 * m) = Q.coeff m := by
  have hQ := poly_as_sum Q (le_max_left Q.natDegree m)
  conv_lhs => rw [hQ, Polynomial.sum_comp, finsetSum_coeff]
  conv_rhs => rw [hQ, finsetSum_coeff]
  refine sum_congr rfl fun k _ => ?_
  rw [Polynomial.mul_comp, C_comp, Polynomial.pow_comp, X_comp, ← pow_mul,
    coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  by_cases h : m = k
  · subst h; simp
  · simp [h, show 2 * m ≠ 2 * k by omega]

private theorem coeff_comp_X_sq_odd {K : Type} [Field K] (Q : K[X]) (m : ℕ) :
    (Q.comp (X ^ 2)).coeff (2 * m + 1) = 0 := by
  have hQ := poly_as_sum Q (le_refl Q.natDegree)
  conv_lhs => rw [hQ, Polynomial.sum_comp, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  rw [Polynomial.mul_comp, C_comp, Polynomial.pow_comp, X_comp, ← pow_mul,
    coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

private theorem coeff_X_mul_comp_X_sq_even {K : Type} [Field K] (Q : K[X]) (m : ℕ) :
    (X * Q.comp (X ^ 2)).coeff (2 * m) = 0 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_X_mul, coeff_comp_X_sq_odd]

private theorem coeff_X_mul_comp_X_sq_odd {K : Type} [Field K] (Q : K[X]) (m : ℕ) :
    (X * Q.comp (X ^ 2)).coeff (2 * m + 1) = Q.coeff m := by
  rw [coeff_X_mul, coeff_comp_X_sq_even]

theorem parityMap_comp_X_sq {K : Type} [Field K] {Q : K[X]} (hQ : Q.natDegree ≤ 512) :
    parityMap K (Q.comp (X ^ 2)) = Q.eval (-1) := by
  rw [parityMap_apply, Q.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_comp_X_sq_even, mul_comm]

theorem parityMap_X_mul_comp_X_sq {K : Type} [Field K] (Q : K[X]) :
    parityMap K (X * Q.comp (X ^ 2)) = 0 := by
  rw [parityMap_apply]
  apply Finset.sum_eq_zero
  intro m _
  rw [coeff_X_mul_comp_X_sq_even, mul_zero]

theorem parityMap_circleBasis {K : Type} [Field K] (c : IOP.Row → K) :
    parityMap K ((circleBasis K).poly c) = 0 := by
  rw [circleBasis_evenOdd]
  dsimp only
  rw [map_add, parityMap_X_mul_comp_X_sq, add_zero]
  have hdeg : ((1 + X) * ((1 + X) * homog255U K ((lineBasis K).poly (fun m => c (m, 0))) +
      (1 - X) * homog255U K ((lineBasis K).poly (fun m => c (m, 2))))).natDegree ≤ 512 := by
    have hd1p : (1 + X : K[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have hd1m : (1 - X : K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have h0 := homog255U_natDegree ((lineBasis K).poly (fun m => c (m, 0)))
    have h2 := homog255U_natDegree ((lineBasis K).poly (fun m => c (m, 2)))
    have hsum : ((1 + X) * homog255U K ((lineBasis K).poly (fun m => c (m, 0))) +
        (1 - X) * homog255U K ((lineBasis K).poly (fun m => c (m, 2)))).natDegree ≤ 511 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by omega)
      · exact natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by omega)
  rw [parityMap_comp_X_sq hdeg]
  simp

private theorem evenOdd_eq_zero {K : Type} [Field K] {E O : K[X]}
    (h : E.comp (X ^ 2) + X * O.comp (X ^ 2) = 0) : E = 0 ∧ O = 0 := by
  constructor
  · ext m
    have hm := congrArg (fun P : K[X] => P.coeff (2 * m)) h
    rw [coeff_add, coeff_comp_X_sq_even, coeff_X_mul_comp_X_sq_even, add_zero, coeff_zero] at hm
    exact hm
  · ext m
    have hm := congrArg (fun P : K[X] => P.coeff (2 * m + 1)) h
    rw [coeff_add, coeff_comp_X_sq_odd, coeff_X_mul_comp_X_sq_odd, zero_add, coeff_zero] at hm
    exact hm

private theorem evenOdd_decomp {K : Type} [Field K] (P : K[X]) (hP : P.natDegree ≤ 1024) :
    ∃ E O : K[X], E.natDegree ≤ 512 ∧ O.natDegree ≤ 511 ∧
      P = E.comp (X ^ 2) + X * O.comp (X ^ 2) := by
  let E : K[X] := ∑ m ∈ range 513, C (P.coeff (2 * m)) * X ^ m
  let O : K[X] := ∑ m ∈ range 512, C (P.coeff (2 * m + 1)) * X ^ m
  have hEdeg : E.natDegree ≤ 512 :=
    natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.lt_succ_iff.mp (mem_range.mp hm))
  have hOdeg : O.natDegree ≤ 511 :=
    natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.lt_succ_iff.mp (mem_range.mp hm))
  have hEcoeff (m : ℕ) : E.coeff m = if m < 513 then P.coeff (2 * m) else 0 := by
    simp only [E, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hm : m < 513
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (mem_range.mpr hm)).elim
    · simp only [hm, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k hk
      have hkm : m ≠ k := by have := mem_range.mp hk; omega
      simp [hkm]
  have hOcoeff (m : ℕ) : O.coeff m = if m < 512 then P.coeff (2 * m + 1) else 0 := by
    simp only [O, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hm : m < 512
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (mem_range.mpr hm)).elim
    · simp only [hm, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k hk
      have hkm : m ≠ k := by have := mem_range.mp hk; omega
      simp [hkm]
  refine ⟨E, O, hEdeg, hOdeg, ?_⟩
  ext n
  rw [coeff_add]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [coeff_comp_X_sq_even, coeff_X_mul_comp_X_sq_even, add_zero, hEcoeff]
    split_ifs with hm
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [coeff_comp_X_sq_odd, coeff_X_mul_comp_X_sq_odd, zero_add, hOcoeff]
    split_ifs with hm
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem homog511_pair_eq {K : Type} [Field K] {f g : K[X]}
    (hf : f.natDegree ≤ 255) (hg : g.natDegree ≤ 255) :
    (1 + X) * homog255U K f + (1 - X) * homog255U K g =
      homog 511 (f.comp (C 2 * X ^ 2 - 1) + X * g.comp (C 2 * X ^ 2 - 1)) := by
  have hd2 : (C 2 * X ^ 2 - 1 : K[X]).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hfc : (f.comp (C 2 * X ^ 2 - 1)).natDegree ≤ 510 :=
    natDegree_comp_le.trans (Nat.mul_le_mul hf hd2)
  have hgc : (g.comp (C 2 * X ^ 2 - 1)).natDegree ≤ 510 :=
    natDegree_comp_le.trans (Nat.mul_le_mul hg hd2)
  rw [homog_add, homog255U_eq_homog hf, homog255U_eq_homog hg]
  congr 1
  · have hm := homog_mul (K := K) (d₁ := 1) (d₂ := 510) (by simp : (1 : K[X]).natDegree ≤ 1) hfc
    rw [one_mul, homog_one, pow_one] at hm
    exact hm.symm
  · have hm := homog_mul (K := K) (d₁ := 1) (d₂ := 510) (by simp : (X : K[X]).natDegree ≤ 1) hgc
    have hX : homog 1 (X : K[X]) = 1 - X := by simpa using homog_X_pow (K := K) (d := 1) (k := 1) le_rfl
    rw [hX] at hm
    exact hm.symm

theorem circleBasis_inj {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Injective (circleBasis K).poly := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  rw [circleBasis_evenOdd] at hc
  dsimp only at hc
  obtain ⟨hE, hO⟩ := evenOdd_eq_zero hc
  have h1p_ne : (1 + X : K[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun P : K[X] => P.coeff 0) h0
    simp at this
  have hC2_ne : (C 2 : K[X]) ≠ 0 := C_ne_zero.mpr h2
  have hE' := (mul_eq_zero.mp hE).resolve_left h1p_ne
  have hO' := (mul_eq_zero.mp hO).resolve_left hC2_ne
  have cancel_pair : ∀ (a b : Lane),
      (1 + X) * homog255U K ((lineBasis K).poly (fun m => c (m, a))) +
      (1 - X) * homog255U K ((lineBasis K).poly (fun m => c (m, b))) = 0 →
      (∀ m, c (m, a) = 0) ∧ (∀ m, c (m, b) = 0) := by
    intro a b hab
    let fa := (lineBasis K).poly (fun m => c (m, a))
    let fb := (lineBasis K).poly (fun m => c (m, b))
    have hfa : fa.natDegree ≤ 255 := lineBasis_degree h2 _
    have hfb : fb.natDegree ≤ 255 := lineBasis_degree h2 _
    have hd2 : (C 2 * X ^ 2 - 1 : K[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    have hRdeg : (fa.comp (C 2 * X ^ 2 - 1) + X * fb.comp (C 2 * X ^ 2 - 1)).natDegree ≤ 511 := by
      have h1 : (fa.comp (C 2 * X ^ 2 - 1)).natDegree ≤ 510 :=
        natDegree_comp_le.trans (Nat.mul_le_mul hfa hd2)
      have h2' : (fb.comp (C 2 * X ^ 2 - 1)).natDegree ≤ 510 :=
        natDegree_comp_le.trans (Nat.mul_le_mul hfb hd2)
      refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
      exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    rw [homog511_pair_eq hfa hfb] at hab
    have hinv := congrArg (homog 511) hab
    rw [homog_zero, homog_invol hRdeg] at hinv
    have hR0 : fa.comp (C 2 * X ^ 2 - 1) + X * fb.comp (C 2 * X ^ 2 - 1) = 0 :=
      (mul_eq_zero.mp hinv).resolve_left (C_ne_zero.mpr (pow_ne_zero 511 h2))
    have hsplit : (fa.comp (C 2 * X - 1)).comp (X ^ 2) +
        X * (fb.comp (C 2 * X - 1)).comp (X ^ 2) = 0 := by
      simpa only [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.mul_comp, C_comp,
        X_comp, Polynomial.one_comp] using hR0
    obtain ⟨ha0, hb0⟩ := evenOdd_eq_zero hsplit
    have inv_lin (P : K[X]) (hP : P.comp (C 2 * X - 1) = 0) : P = 0 := by
      have hcomp := congrArg (fun Q : K[X] => Q.comp (C (2⁻¹ : K) * (X + 1))) hP
      rw [Polynomial.comp_assoc, Polynomial.zero_comp] at hcomp
      have hid : (C 2 * X - 1 : K[X]).comp (C (2⁻¹ : K) * (X + 1)) = X := by
        simp only [Polynomial.sub_comp, Polynomial.mul_comp, C_comp, X_comp, Polynomial.one_comp]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ h2, C_1, one_mul, add_sub_cancel_right]
      rw [hid, Polynomial.comp_X] at hcomp
      exact hcomp
    have hfa0 : fa = 0 := inv_lin fa ha0
    have hfb0 : fb = 0 := inv_lin fb hb0
    exact ⟨fun m => congrFun (lineBasis_inj h2 (hfa0.trans (map_zero _).symm)) m,
      fun m => congrFun (lineBasis_inj h2 (hfb0.trans (map_zero _).symm)) m⟩
  obtain ⟨hc0, hc2⟩ := cancel_pair 0 2 hE'
  obtain ⟨hc1, hc3⟩ := cancel_pair 1 3 hO'
  ext ⟨m, ⟨b, hb⟩⟩
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hc0 m
  · exact hc1 m
  · exact hc2 m
  · exact hc3 m

private theorem split_511 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (Q : K[X]) (hQ : Q.natDegree ≤ 511) :
    ∃ f g : K[X], f.natDegree ≤ 255 ∧ g.natDegree ≤ 255 ∧
      (1 + X) * homog255U K f + (1 - X) * homog255U K g = Q := by
  let R : K[X] := C (((2 : K) ^ 511)⁻¹) * homog 511 Q
  have hRdeg : R.natDegree ≤ 511 := (natDegree_C_mul_le _ _).trans (homog_natDegree 511 Q)
  have hhomR : homog 511 R = Q := by
    rw [homog_C_mul, homog_invol hQ, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ (pow_ne_zero 511 h2), C_1, one_mul]
  obtain ⟨E, O, _, _, hEO⟩ := evenOdd_decomp R (hRdeg.trans (by decide))
  have hE255 : E.natDegree ≤ 255 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    have hcoeff := congrArg (fun P : K[X] => P.coeff (2 * m)) hEO
    rw [coeff_add, coeff_comp_X_sq_even, coeff_X_mul_comp_X_sq_even, add_zero] at hcoeff
    rw [← hcoeff]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hO255 : O.natDegree ≤ 255 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    have hcoeff := congrArg (fun P : K[X] => P.coeff (2 * m + 1)) hEO
    rw [coeff_add, coeff_comp_X_sq_odd, coeff_X_mul_comp_X_sq_odd, zero_add] at hcoeff
    rw [← hcoeff]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  let lin : K[X] := C (2⁻¹ : K) * (X + 1)
  have hlin_deg : lin.natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
  let f : K[X] := E.comp lin
  let g : K[X] := O.comp lin
  have hfdeg : f.natDegree ≤ 255 := natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hE255 hlin_deg)
  have hgdeg : g.natDegree ≤ 255 := natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hO255 hlin_deg)
  have hcomp_id : lin.comp (C 2 * X ^ 2 - 1) = X ^ 2 := by
    simp only [lin, Polynomial.mul_comp, Polynomial.add_comp, C_comp, X_comp, Polynomial.one_comp]
    rw [sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h2, C_1, one_mul]
  refine ⟨f, g, hfdeg, hgdeg, ?_⟩
  rw [homog511_pair_eq hfdeg hgdeg]
  have hR_eq : f.comp (C 2 * X ^ 2 - 1) + X * g.comp (C 2 * X ^ 2 - 1) = R := by
    simp only [f, g, Polynomial.comp_assoc, hcomp_id]
    exact hEO.symm
  rw [hR_eq, hhomR]

theorem circleBasis_spans {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (P : K[X])
    (hP : P.natDegree ≤ 1024) (hpar : parityMap K P = 0) :
    ∃ c : IOP.Row → K, (circleBasis K).poly c = P := by
  obtain ⟨E, O, hEdeg, hOdeg, hEO⟩ := evenOdd_decomp P hP
  have hEval : E.eval (-1) = 0 := by
    rw [hEO, map_add, parityMap_X_mul_comp_X_sq, add_zero, parityMap_comp_X_sq hEdeg] at hpar
    exact hpar
  have hdvd : (X - C (-1) : K[X]) ∣ E := dvd_iff_isRoot.mpr hEval
  obtain ⟨Q₀, hQ₀⟩ := hdvd
  have h1p : (X - C (-1) : K[X]) = 1 + X := by rw [map_neg, map_one, sub_neg_eq_add, add_comm]
  rw [h1p] at hQ₀
  have hQ₀deg : Q₀.natDegree ≤ 511 := by
    by_cases h0 : Q₀ = 0
    · simp [h0]
    · have h1p_ne : (1 + X : K[X]) ≠ 0 := by
        intro h; have := congrArg (fun q : K[X] => q.coeff 0) h; simp at this
      have h1p_deg : (1 + X : K[X]).natDegree = 1 := by
        rw [add_comm]; exact natDegree_X_add_C 1
      have := natDegree_mul h1p_ne h0
      rw [← hQ₀, h1p_deg] at this
      omega
  let Q₁ : K[X] := C (2⁻¹ : K) * O
  have hQ₁deg : Q₁.natDegree ≤ 511 := (natDegree_C_mul_le _ _).trans hOdeg
  obtain ⟨f0, f2, hf0, hf2, h02⟩ := split_511 h2 Q₀ hQ₀deg
  obtain ⟨f1, f3, hf1, hf3, h13⟩ := split_511 h2 Q₁ hQ₁deg
  obtain ⟨c0, hc0⟩ := lineBasis_spans h2 f0 hf0
  obtain ⟨c1, hc1⟩ := lineBasis_spans h2 f1 hf1
  obtain ⟨c2, hc2⟩ := lineBasis_spans h2 f2 hf2
  obtain ⟨c3, hc3⟩ := lineBasis_spans h2 f3 hf3
  let c : IOP.Row → K := fun r =>
    if r.2.val = 0 then c0 r.1
    else if r.2.val = 1 then c1 r.1
    else if r.2.val = 2 then c2 r.1
    else c3 r.1
  refine ⟨c, ?_⟩
  rw [circleBasis_evenOdd]
  have hfun0 : (fun m => c (m, 0)) = c0 := by funext m; simp [c]
  have hfun1 : (fun m => c (m, 1)) = c1 := by funext m; simp [c]
  have hfun2 : (fun m => c (m, 2)) = c2 := by funext m; simp [c]
  have hfun3 : (fun m => c (m, 3)) = c3 := by funext m; simp [c]
  dsimp only
  rw [hfun0, hfun1, hfun2, hfun3, hc0, hc1, hc2, hc3, h02, h13, ← hQ₀]
  have h2Q₁ : C 2 * Q₁ = O := by
    simp only [Q₁, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h2, C_1, one_mul]
  rw [h2Q₁, ← hEO]

/-! ### Part 6: Exact first-fold inverse `inv₀Equiv` (`fold::phi` + stereographic rescaling) -/

/-- Exact V2 circle-fold inverse (`fold.rs:15-26`, `f5w24_one_tx.rs:84-90,118-125`),
absorbing the stereographic denominator factor `ds s = (1 + t_{u,s}^2)^512`. -/
def inv₀Fun {K : Type} [Field K] (xu yu : K) (ds : Lane → K) (a : Lane → K) (j : Lane) : K :=
  if j.val = 0 then (a 0 / ds 0 + a 1 / ds 1 + a 2 / ds 2 + a 3 / ds 3) / 4
  else if j.val = 1 then (a 0 / ds 0 - a 1 / ds 1 - a 2 / ds 2 + a 3 / ds 3) / (4 * yu)
  else if j.val = 2 then (a 0 / ds 0 + a 1 / ds 1 - a 2 / ds 2 - a 3 / ds 3) / (4 * xu)
  else (a 0 / ds 0 - a 1 / ds 1 + a 2 / ds 2 - a 3 / ds 3) / (4 * xu * yu)

/-- Forward four-point circle evaluation (`fold.rs:28-39`) multiplied by `ds s`. -/
def fwd₀Fun {K : Type} [Field K] (xu yu : K) (ds : Lane → K) (h : Lane → K) (j : Lane) : K :=
  if j.val = 0 then ds 0 * (h 0 + yu * h 1 + xu * h 2 + xu * yu * h 3)
  else if j.val = 1 then ds 1 * (h 0 - yu * h 1 + xu * h 2 - xu * yu * h 3)
  else if j.val = 2 then ds 2 * (h 0 - yu * h 1 - xu * h 2 + xu * yu * h 3)
  else ds 3 * (h 0 + yu * h 1 - xu * h 2 - xu * yu * h 3)

theorem inv₀_fwd₀ {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {xu yu : K} {ds : Lane → K}
    (hx : xu ≠ 0) (hy : yu ≠ 0) (hds : ∀ s, ds s ≠ 0) (h : Lane → K) :
    inv₀Fun xu yu ds (fwd₀Fun xu yu ds h) = h := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hd0 := hds 0; have hd1 := hds 1; have hd2 := hds 2; have hd3 := hds 3
  ext ⟨j, hj⟩
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [inv₀Fun, fwd₀Fun]; field_simp [h4, hx, hy, hd0, hd1, hd2, hd3]; ring
  · simp [inv₀Fun, fwd₀Fun]; field_simp [h4, hx, hy, hd0, hd1, hd2, hd3]; ring
  · simp [inv₀Fun, fwd₀Fun]; field_simp [h4, hx, hy, hd0, hd1, hd2, hd3]; ring
  · simp [inv₀Fun, fwd₀Fun]; field_simp [h4, hx, hy, hd0, hd1, hd2, hd3]; ring

theorem fwd₀_inv₀ {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {xu yu : K} {ds : Lane → K}
    (hx : xu ≠ 0) (hy : yu ≠ 0) (hds : ∀ s, ds s ≠ 0) (a : Lane → K) :
    fwd₀Fun xu yu ds (inv₀Fun xu yu ds a) = a := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hd0 := hds 0; have hd1 := hds 1; have hd2 := hds 2; have hd3 := hds 3
  ext ⟨j, hj⟩
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [inv₀Fun, fwd₀Fun]; field_simp [h4, hx, hy, hd0, hd1, hd2, hd3]; ring
  · simp [inv₀Fun, fwd₀Fun]; field_simp [h4, hx, hy, hd0, hd1, hd2, hd3]; ring
  · simp [inv₀Fun, fwd₀Fun]; field_simp [h4, hx, hy, hd0, hd1, hd2, hd3]; ring
  · simp [inv₀Fun, fwd₀Fun]; field_simp [h4, hx, hy, hd0, hd1, hd2, hd3]; ring

def inv₀Equiv {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {xu yu : K} {ds : Lane → K}
    (hx : xu ≠ 0) (hy : yu ≠ 0) (hds : ∀ s, ds s ≠ 0) : (Lane → K) ≃ (Lane → K) where
  toFun := inv₀Fun xu yu ds
  invFun := fwd₀Fun xu yu ds
  left_inv := fwd₀_inv₀ h2 hx hy hds
  right_inv := inv₀_fwd₀ h2 hx hy hds

private theorem fwd₀_quad {K : Type} [Field K] (xu yu : K) (ds h : Lane → K) :
    (ds 0 * (h 0 + yu * h 1 + xu * h 2 + xu * yu * h 3) = fwd₀Fun xu yu ds h 0) ∧
    (ds 1 * (h 0 + (-yu) * h 1 + xu * h 2 + xu * (-yu) * h 3) = fwd₀Fun xu yu ds h 1) ∧
    (ds 2 * (h 0 + (-yu) * h 1 + (-xu) * h 2 + (-xu) * (-yu) * h 3) = fwd₀Fun xu yu ds h 2) ∧
    (ds 3 * (h 0 + yu * h 1 + (-xu) * h 2 + (-xu) * yu * h 3) = fwd₀Fun xu yu ds h 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fwd₀Fun, Fin.val_zero, ↓reduceIte]
  · simp only [fwd₀Fun, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; ring
  · simp only [fwd₀Fun, show (2 : Lane).val = 2 from rfl, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; ring
  · simp only [fwd₀Fun, show (3 : Lane).val = 3 from rfl, show (3 : ℕ) ≠ 0 by decide,
      show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; ring

private theorem circleBasis_localEval_abstract {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (c : IOP.Row → K) (xu yu yv : K) (ts : Lane → K)
    (hx : xu ≠ 0) (hy : yu ≠ 0) (ht : ∀ s, 1 + (ts s) ^ 2 ≠ 0)
    (hyv : 2 * xu ^ 2 - 1 = yv)
    (hx0 : (1 - (ts 0) ^ 2) / (1 + (ts 0) ^ 2) = xu)
    (hy0 : (2 * ts 0) / (1 + (ts 0) ^ 2) = yu)
    (hx1 : (1 - (ts 1) ^ 2) / (1 + (ts 1) ^ 2) = xu)
    (hy1 : (2 * ts 1) / (1 + (ts 1) ^ 2) = -yu)
    (hx2 : (1 - (ts 2) ^ 2) / (1 + (ts 2) ^ 2) = -xu)
    (hy2 : (2 * ts 2) / (1 + (ts 2) ^ 2) = -yu)
    (hx3 : (1 - (ts 3) ^ 2) / (1 + (ts 3) ^ 2) = -xu)
    (hy3 : (2 * ts 3) / (1 + (ts 3) ^ 2) = yu)
    (b : Lane) :
    inv₀Equiv h2 hx hy (fun s => pow_ne_zero 512 (ht s))
      (fun s => ((circleBasis K).poly c).eval (ts s)) b =
      ((lineBasis K).poly (fun m => c (m, b))).eval yv := by
  let ds : Lane → K := fun s => (1 + (ts s) ^ 2) ^ 512
  let h : Lane → K := fun j => ((lineBasis K).poly (fun m => c (m, j))).eval yv
  obtain ⟨hq0, hq1, hq2, hq3⟩ := fwd₀_quad xu yu ds h
  have heval : (fun s => ((circleBasis K).poly c).eval (ts s)) = fwd₀Fun xu yu ds h := by
    funext s
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
      rcases s with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [circleBasis_eval h2 c (ht 0)]; dsimp only; rw [hx0, hy0, hyv]; exact hq0
    · rw [circleBasis_eval h2 c (ht 1)]; dsimp only; rw [hx1, hy1, hyv]; exact hq1
    · rw [circleBasis_eval h2 c (ht 2)]; dsimp only; rw [hx2, hy2, neg_sq, hyv]; exact hq2
    · rw [circleBasis_eval h2 c (ht 3)]; dsimp only; rw [hx3, hy3, neg_sq, hyv]; exact hq3
  rw [heval]
  exact congrFun (inv₀_fwd₀ h2 hx hy (fun s => pow_ne_zero 512 (ht s)) h) b

private theorem fromStereo_map_fst {K : Type} [Field K] (φ : M →+* K) (u : Line₁) (s : Lane) :
    (1 - (φ (tNode (u, s))) ^ 2) / (1 + (φ (tNode (u, s))) ^ 2) = φ (storedPt (u, s)).1 := by
  have hxM := congrArg Prod.fst (fromStereo_tNode (u, s))
  change (1 - (tNode (u, s)) ^ 2) / (1 + (tNode (u, s)) ^ 2) = _ at hxM
  rw [← hxM]; simp only [map_div₀, map_sub, map_add, map_one, map_pow]

private theorem fromStereo_map_snd {K : Type} [Field K] (φ : M →+* K) (u : Line₁) (s : Lane) :
    (2 * φ (tNode (u, s))) / (1 + (φ (tNode (u, s))) ^ 2) = φ (storedPt (u, s)).2 := by
  have hyM := congrArg Prod.snd (fromStereo_tNode (u, s))
  change (2 * tNode (u, s)) / (1 + (tNode (u, s)) ^ 2) = _ at hyM
  rw [← hyM]; simp only [map_div₀, map_mul, map_ofNat, map_add, map_one, map_pow]

private theorem fst_of_eq {p : M × M} {a b : M} (h : p = (a, b)) : p.1 = a := by
  cases h; rfl

private theorem snd_of_eq {p : M × M} {a b : M} (h : p = (a, b)) : p.2 = b := by
  cases h; rfl

private theorem storedPt_lane0_fst (u : Line₁) : (storedPt (u, 0)).1 = (fibrePt u).1 :=
  fst_of_eq (by simp only [storedPt, Fin.val_zero, ↓reduceIte]; rfl)

private theorem storedPt_lane0_snd (u : Line₁) : (storedPt (u, 0)).2 = (fibrePt u).2 :=
  snd_of_eq (by simp only [storedPt, Fin.val_zero, ↓reduceIte]; rfl)

private theorem storedPt_lane1_fst (u : Line₁) : (storedPt (u, 1)).1 = (fibrePt u).1 :=
  fst_of_eq (by simp only [storedPt, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rfl)

private theorem storedPt_lane1_snd (u : Line₁) : (storedPt (u, 1)).2 = -(fibrePt u).2 :=
  snd_of_eq (by simp only [storedPt, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rfl)

private theorem storedPt_lane2_fst (u : Line₁) : (storedPt (u, 2)).1 = -(fibrePt u).1 :=
  fst_of_eq (by simp only [storedPt, show (2 : Lane).val = 2 from rfl,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rfl)

private theorem storedPt_lane2_snd (u : Line₁) : (storedPt (u, 2)).2 = -(fibrePt u).2 :=
  snd_of_eq (by simp only [storedPt, show (2 : Lane).val = 2 from rfl,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rfl)

private theorem storedPt_lane3_fst (u : Line₁) : (storedPt (u, 3)).1 = -(fibrePt u).1 :=
  fst_of_eq (by simp only [storedPt, show (3 : Lane).val = 3 from rfl,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; rfl)

private theorem storedPt_lane3_snd (u : Line₁) : (storedPt (u, 3)).2 = (fibrePt u).2 :=
  snd_of_eq (by simp only [storedPt, show (3 : Lane).val = 3 from rfl,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; rfl)

theorem circleBasis_localEval {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (φ : M →+* K) (u : Line₁) (c : IOP.Row → K) (b : Lane) :
    let xu := φ (fibrePt u).1
    let yu := φ (fibrePt u).2
    let ds : Lane → K := fun s => (1 + (φ (tNode (u, s))) ^ 2) ^ 512
    have hx : xu ≠ 0 := fun h => fibrePt_fst_ne_zero u (φ.injective (h.trans (map_zero φ).symm))
    have hy : yu ≠ 0 := fun h => fibrePt_snd_ne_zero u (φ.injective (h.trans (map_zero φ).symm))
    have hds : ∀ s, ds s ≠ 0 := fun s => pow_ne_zero 512 (by
      have h1 := one_add_sq_ne_zero_M (tNode (u, s))
      intro h0
      apply h1
      apply φ.injective
      simpa only [map_add, map_one, map_pow, map_zero] using h0)
    inv₀Equiv h2 hx hy hds (fun s => ((circleBasis K).poly c).eval (φ (tNode (u, s)))) b =
      ((lineBasis K).poly (fun m => c (m, b))).eval (φ (yNode u)) := by
  intro xu yu ds hx hy hds
  have ht : ∀ s, 1 + (φ (tNode (u, s))) ^ 2 ≠ 0 := fun s h0 =>
    one_add_sq_ne_zero_M (tNode (u, s))
      (φ.injective (by simpa only [map_add, map_one, map_pow, map_zero] using h0))
  have hyv : 2 * xu ^ 2 - 1 = φ (yNode u) := by
    simp only [xu, yNode, map_sub, map_mul, map_pow, map_ofNat, map_one]
  exact circleBasis_localEval_abstract h2 c xu yu (φ (yNode u)) (fun s => φ (tNode (u, s)))
    hx hy ht hyv
    (by rw [fromStereo_map_fst, storedPt_lane0_fst])
    (by rw [fromStereo_map_snd, storedPt_lane0_snd])
    (by rw [fromStereo_map_fst, storedPt_lane1_fst])
    (by rw [fromStereo_map_snd, storedPt_lane1_snd, map_neg])
    (by rw [fromStereo_map_fst, storedPt_lane2_fst, map_neg])
    (by rw [fromStereo_map_snd, storedPt_lane2_snd, map_neg])
    (by rw [fromStereo_map_fst, storedPt_lane3_fst, map_neg])
    (by rw [fromStereo_map_snd, storedPt_lane3_snd]) b

#print axioms circleBasis_inj
#print axioms circleBasis_spans
#print axioms parityMap_circleBasis
#print axioms circleBasis_localEval

end V2.Sound.Geom
