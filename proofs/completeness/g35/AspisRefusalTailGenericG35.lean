import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators

/-! # G35 Generic Lemmas for `G4eTailPass` (`remMon` monic polynomial remainder + `12 + 6` block det) -/

set_option autoImplicit false

namespace AspisG35.TailGeneric

open scoped BigOperators
open Matrix Finset

/-- Elementary monic nodal polynomial `∏_{q : Fin n} (X - C (MvPolynomial.X q))` over `MvPolynomial (Fin n) K`. -/
noncomputable def nodalPoly (K : Type*) [CommRing K] (n : ℕ) : Polynomial (MvPolynomial (Fin n) K) :=
  ∏ q : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X q))

theorem nodalPoly_coeff_deg_le {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (s : Finset (Fin n)) (j : ℕ),
      ((∏ q ∈ s, (Polynomial.X - Polynomial.C (MvPolynomial.X q) :
        Polynomial (MvPolynomial (Fin n) K))).coeff j).totalDegree ≤ s.card - j := by
  intro n s
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp [Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    intro j
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ q ∈ s, (Polynomial.X - Polynomial.C (MvPolynomial.X q) :
      Polynomial (MvPolynomial (Fin n) K))
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · cases j with
      | zero => simp
      | succ j' =>
        rw [Polynomial.coeff_X_mul]
        exact (ih j').trans (by omega)
    · have hX : (MvPolynomial.X a : MvPolynomial (Fin n) K).totalDegree ≤ 1 := by
        rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      by_cases hj : j ≤ s.card
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by have := ih j; omega)
      · have hdegP : P.natDegree ≤ s.card := by
          have haux : ∀ (t : Finset (Fin n)),
              (∏ q ∈ t, (Polynomial.X - Polynomial.C (MvPolynomial.X q) :
                Polynomial (MvPolynomial (Fin n) K))).natDegree ≤ t.card := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp
            | insert b t hb iht =>
              rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb]
              refine (Polynomial.natDegree_mul_le).trans ?_
              have hlin : (Polynomial.X - Polynomial.C (MvPolynomial.X b) :
                  Polynomial (MvPolynomial (Fin n) K)).natDegree ≤ 1 :=
                (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
              omega
          exact haux s
        have h0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, mul_zero, MvPolynomial.totalDegree_zero]
        exact Nat.zero_le _

/-- Remainder coefficients of `X^k mod nodalPoly K n`:
`X^k ≡ ∑ j : Fin n, remMon K n k j * X^j (mod nodalPoly K n)`. -/
noncomputable def remMon (K : Type*) [CommRing K] (n : ℕ) : ℕ → Fin n → MvPolynomial (Fin n) K
  | 0, j => if j.val = 0 then 1 else 0
  | k + 1, j =>
    (if h : 0 < j.val then remMon K n k ⟨j.val - 1, by omega⟩ else 0) -
    (if hn : 0 < n then remMon K n k ⟨n - 1, by omega⟩ else 0) * (nodalPoly K n).coeff j.val

theorem remMon_totalDegree_le {K : Type*} [CommRing K] (n : ℕ) :
    ∀ (k : ℕ) (j : Fin n), (remMon K n k j).totalDegree ≤ k - j.val
  | 0, j => by
    unfold remMon
    split_ifs <;> simp
  | k + 1, j => by
    unfold remMon
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · split_ifs with h
      · exact (remMon_totalDegree_le n k ⟨j.val - 1, by omega⟩).trans (by dsimp; omega)
      · simp
    · split_ifs with hn
      · by_cases hk : k < n - 1
        · have hzero : remMon K n k ⟨n - 1, by omega⟩ = 0 := by
            have hlt : ∀ (m : ℕ) (i : Fin n), m < i.val → remMon K n m i = 0 := by
              intro m
              induction m with
              | zero =>
                intro i hi; unfold remMon; simp [show i.val ≠ 0 by omega]
              | succ m ihm =>
                intro i hi; unfold remMon
                have h1 : (if h : 0 < i.val then remMon K n m ⟨i.val - 1, by omega⟩ else 0) = 0 := by
                  split_ifs with h
                  · exact ihm ⟨i.val - 1, by omega⟩ (by dsimp; omega)
                  · rfl
                have h2 : (if hn : 0 < n then remMon K n m ⟨n - 1, by omega⟩ else 0) = 0 := by
                  split_ifs
                  exact ihm ⟨n - 1, by omega⟩ (by dsimp; omega)
                rw [h1, h2, zero_mul, sub_zero]
            exact hlt k ⟨n - 1, by omega⟩ hk
          rw [hzero, zero_mul, MvPolynomial.totalDegree_zero]
          exact Nat.zero_le _
        · have hd1 := remMon_totalDegree_le (K := K) n k ⟨n - 1, by omega⟩
          have hd2 : ((nodalPoly K n).coeff j.val).totalDegree ≤ n - j.val := by
            simpa [nodalPoly] using nodalPoly_coeff_deg_le (K := K) n Finset.univ j.val
          have hjlt := j.isLt
          exact (MvPolynomial.totalDegree_mul _ _).trans (by dsimp at hd1; omega)
      · simp

theorem remMon_eval_eq {K : Type*} [CommRing K] [Nontrivial K] (n : ℕ) (hn : 0 < n)
    (u : Fin n → K) (q : Fin n) :
    ∀ k : ℕ, ∑ j : Fin n, MvPolynomial.eval u (remMon K n k j) * (u q) ^ j.val = (u q) ^ k := by
  have hroot : (u q) ^ n + ∑ j : Fin n, MvPolynomial.eval u ((nodalPoly K n).coeff j.val) * (u q) ^ j.val = 0 := by
    have hev : Polynomial.eval (u q) ((nodalPoly K n).map (MvPolynomial.eval u)) = 0 := by
      unfold nodalPoly
      rw [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, MvPolynomial.eval_X]
    set P := (nodalPoly K n).map (MvPolynomial.eval u)
    have hP_eq : P = ∏ i : Fin n, (Polynomial.X - Polynomial.C (u i)) := by
      dsimp only [P]; unfold nodalPoly
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, MvPolynomial.eval_X]
    have hmon : P.Monic := by
      rw [hP_eq]; exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    have hdeg : P.natDegree = n := by
      rw [hP_eq, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
      simp
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at hev
    have hlead : P.coeff n = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    rw [hlead, one_mul, add_comm] at hev
    convert hev using 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [P, Polynomial.coeff_map]
  have hpow_n : (u q) ^ n = - ∑ j : Fin n, MvPolynomial.eval u ((nodalPoly K n).coeff j.val) * (u q) ^ j.val :=
    eq_neg_of_add_eq_zero_left hroot
  intro k
  induction k with
  | zero =>
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [remMon]
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [remMon, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | succ k ih =>
    rw [pow_succ, ← ih, Finset.sum_mul]
    simp only [remMon, map_sub, map_mul, dite_eq_left hn, sub_mul, Finset.sum_sub_distrib]
    have hshift : ∑ j : Fin n,
        (MvPolynomial.eval u (if h : 0 < j.val then remMon K n k ⟨j.val - 1, by omega⟩ else 0)) * (u q) ^ j.val =
        (∑ j : Fin n, MvPolynomial.eval u (remMon K n k j) * (u q) ^ j.val * u q) -
          MvPolynomial.eval u (remMon K n k ⟨n - 1, by omega⟩) * (u q) ^ n := by
      have hsplit : ∑ j : Fin n, MvPolynomial.eval u (remMon K n k j) * (u q) ^ j.val * u q =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - 1),
            MvPolynomial.eval u (remMon K n k j) * (u q) ^ (j.val + 1)) +
          MvPolynomial.eval u (remMon K n k ⟨n - 1, by omega⟩) * (u q) ^ n := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)), add_comm]
        congr 1
        · refine Finset.sum_congr ?_ fun j _ => by rw [mul_assoc, ← pow_succ]
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter]
          rw [ne_eq, Fin.ext_iff]
          change ¬ (j.val = n - 1) ↔ j.val < n - 1
          have hj : j.val < n := j.isLt; omega
        · rw [mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega]
      rw [hsplit, add_sub_cancel_right]
      have h0 : ∑ j : Fin n,
          (MvPolynomial.eval u (if h : 0 < j.val then remMon K n k ⟨j.val - 1, by omega⟩ else 0)) * (u q) ^ j.val =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 < j.val),
            MvPolynomial.eval u (remMon K n k ⟨j.val - 1, by omega⟩) * (u q) ^ j.val := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => 0 < j.val)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ 0 < j.val),
            (MvPolynomial.eval u (if h : 0 < j.val then remMon K n k ⟨j.val - 1, by omega⟩ else 0)) * (u q) ^ j.val = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [hj]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
      rw [h0]
      refine Finset.sum_bij (fun (j : Fin n) hj => (⟨j.val - 1, by omega⟩ : Fin n))
        (fun j hj => by simp at hj ⊢; omega)
        (fun a ha b hb h => by
          simp at ha hb
          have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
        (fun j hj => by
          simp at hj
          refine ⟨⟨j.val + 1, by omega⟩, by simp, ?_⟩
          apply Fin.ext; dsimp)
        (fun j hj => by
          simp at hj
          have hsub : j.val - 1 + 1 = j.val := by omega
          rw [hsub])
    rw [hshift, hpow_n]
    have hmul : ∑ x : Fin n,
        MvPolynomial.eval u (remMon K n k ⟨n - 1, by omega⟩) *
          MvPolynomial.eval u ((nodalPoly K n).coeff x.val) * (u q) ^ x.val =
        MvPolynomial.eval u (remMon K n k ⟨n - 1, by omega⟩) *
          ∑ x : Fin n, MvPolynomial.eval u ((nodalPoly K n).coeff x.val) * (u q) ^ x.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hmul]
    ring

/-! ## `lineBasisPoly`, `remPoly`, and `remLineCoeff` -/

/-- Univariate polynomial version of `lineBasis` parameterized by base polynomial `p`. -/
noncomputable def lineBasisPolyAux (K : Type*) [CommRing K] (p : Polynomial K) (i : ℕ) :
    Polynomial K :=
  if _h : i = 0 then 1
  else (if i % 2 = 0 then 1 else p) * lineBasisPolyAux K (2 * p * p - 1) (i / 2)
termination_by i
decreasing_by omega

noncomputable def lineBasisPoly (K : Type*) [CommRing K] (i : ℕ) : Polynomial K :=
  lineBasisPolyAux K Polynomial.X i

theorem lineBasisPolyAux_natDegree_le {K : Type*} [CommRing K] :
    ∀ (i : ℕ) (p : Polynomial K), (lineBasisPolyAux K p i).natDegree ≤ i * p.natDegree := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro p
    rw [lineBasisPolyAux]
    split_ifs with h0 hmod
    · simp
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (1 : Polynomial K).natDegree = 0 := Polynomial.natDegree_one
      have h2 := ih (i / 2) (by omega) (2 * p * p - 1)
      have hsq : (2 * p * p - 1).natDegree ≤ 2 * p.natDegree := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h2p : (2 * p).natDegree ≤ p.natDegree :=
          (Polynomial.natDegree_mul_le).trans (by
            have : (2 : Polynomial K).natDegree = 0 := by
              rw [show (2 : Polynomial K) = Polynomial.C 2 from rfl, Polynomial.natDegree_C]
            omega)
        omega
      have hmul : (i / 2) * (2 * p * p - 1).natDegree ≤ (i / 2) * (2 * p.natDegree) :=
        Nat.mul_le_mul_left _ hsq
      have hdiv : i / 2 * 2 ≤ i := Nat.div_mul_le_self i 2
      have hle : i / 2 * (2 * p.natDegree) ≤ i * p.natDegree := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hdiv
      omega
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have h2 := ih (i / 2) (by omega) (2 * p * p - 1)
      have hsq : (2 * p * p - 1).natDegree ≤ 2 * p.natDegree := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h2p : (2 * p).natDegree ≤ p.natDegree :=
          (Polynomial.natDegree_mul_le).trans (by
            have : (2 : Polynomial K).natDegree = 0 := by
              rw [show (2 : Polynomial K) = Polynomial.C 2 from rfl, Polynomial.natDegree_C]
            omega)
        omega
      have hmul : (i / 2) * (2 * p * p - 1).natDegree ≤ (i / 2) * (2 * p.natDegree) :=
        Nat.mul_le_mul_left _ hsq
      have hdiv : 1 + i / 2 * 2 = i := by omega
      have hle : p.natDegree + i / 2 * (2 * p.natDegree) = i * p.natDegree := by
        calc p.natDegree + i / 2 * (2 * p.natDegree)
            = (1 + i / 2 * 2) * p.natDegree := by ring
          _ = i * p.natDegree := by rw [hdiv]
      omega

theorem lineBasisPoly_natDegree_le {K : Type*} [CommRing K] (i : ℕ) :
    (lineBasisPoly K i).natDegree ≤ i := by
  unfold lineBasisPoly
  refine (lineBasisPolyAux_natDegree_le i Polynomial.X).trans ?_
  have hX : (Polynomial.X : Polynomial K).natDegree ≤ 1 := Polynomial.natDegree_X_le
  calc i * (Polynomial.X : Polynomial K).natDegree ≤ i * 1 := Nat.mul_le_mul_left i hX
    _ = i := mul_one i

/-- Polynomial remainder of `p` (of `natDegree ≤ d`) modulo `nodalPoly K n`. -/
noncomputable def remPoly (K : Type*) [CommRing K] (n d : ℕ) (p : Polynomial K) (j : Fin n) :
    MvPolynomial (Fin n) K :=
  ∑ k ∈ Finset.range (d + 1), MvPolynomial.C (p.coeff k) * remMon K n k j

private theorem totalDegree_sum_le' {σ K ι : Type*} [CommRing K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) (B : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ B) : (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem remPoly_totalDegree_le {K : Type*} [CommRing K] (n d : ℕ) (p : Polynomial K) (j : Fin n) :
    (remPoly K n d p j).totalDegree ≤ d - j.val := by
  unfold remPoly
  refine totalDegree_sum_le' _ _ _ fun k hk => ?_
  rw [Finset.mem_range] at hk
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (remMon_totalDegree_le n k j).trans (by omega)

theorem remPoly_eval_eq {K : Type*} [CommRing K] [Nontrivial K] (n d : ℕ) (hn : 0 < n)
    (p : Polynomial K) (hp : p.natDegree ≤ d) (u : Fin n → K) (q : Fin n) :
    ∑ j : Fin n, MvPolynomial.eval u (remPoly K n d p j) * (u q) ^ j.val = p.eval (u q) := by
  have hsum : ∑ j : Fin n, MvPolynomial.eval u (remPoly K n d p j) * (u q) ^ j.val =
      ∑ k ∈ Finset.range (d + 1), p.coeff k *
        (∑ j : Fin n, MvPolynomial.eval u (remMon K n k j) * (u q) ^ j.val) := by
    simp only [remPoly, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hterm : ∑ k ∈ Finset.range (d + 1), p.coeff k *
      (∑ j : Fin n, MvPolynomial.eval u (remMon K n k j) * (u q) ^ j.val) =
      ∑ k ∈ Finset.range (d + 1), p.coeff k * (u q) ^ k :=
    Finset.sum_congr rfl fun k _ => by rw [remMon_eval_eq n hn u q k]
  rw [hterm, Polynomial.eval_eq_sum_range' (by omega : p.natDegree < d + 1)]

/-- Polynomial remainder coefficients in the `lineBasis 0 .. n-1` basis, given the constant
change-of-basis inverse matrix `Cinv` satisfying `Cinv * C = 1` where
`C j i = (lineBasisPoly K i).coeff j`. -/
noncomputable def remLineCoeff (K : Type*) [CommRing K] (n : ℕ) (Cinv : Matrix (Fin n) (Fin n) K)
    (d : ℕ) (i : Fin n) : MvPolynomial (Fin n) K :=
  ∑ j : Fin n, MvPolynomial.C (Cinv i j) * remPoly K n d (lineBasisPoly K d) j

theorem remLineCoeff_totalDegree_le {K : Type*} [CommRing K] (n : ℕ)
    (Cinv : Matrix (Fin n) (Fin n) K) (d : ℕ) (i : Fin n) :
    (remLineCoeff K n Cinv d i).totalDegree ≤ d := by
  unfold remLineCoeff
  refine totalDegree_sum_le' _ _ _ fun j _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (remPoly_totalDegree_le n d (lineBasisPoly K d) j).trans (Nat.sub_le d j.val)

theorem remLineCoeff_interp_eq {K : Type*} [Field K] (n : ℕ) (hn : 0 < n)
    (Cinv : Matrix (Fin n) (Fin n) K)
    (hCinv : ∀ j l : Fin n, ∑ i : Fin n, (lineBasisPoly K i.val).coeff l.val * Cinv i j =
      if l = j then 1 else 0)
    (u : Fin n → K) (d : ℕ)
    (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ q i : Fin n, M q i = (lineBasisPoly K i.val).eval (u q))
    (hdet : M.det ≠ 0) :
    M⁻¹.mulVec (fun q => (lineBasisPoly K d).eval (u q)) =
      fun i => MvPolynomial.eval u (remLineCoeff K n Cinv d i) := by
  have hmul : M.mulVec (fun i => MvPolynomial.eval u (remLineCoeff K n Cinv d i)) =
      fun q => (lineBasisPoly K d).eval (u q) := by
    funext q
    simp only [Matrix.mulVec, dotProduct, hM]
    have hexp : ∀ i : Fin n, (lineBasisPoly K i.val).eval (u q) =
        ∑ l : Fin n, (lineBasisPoly K i.val).coeff l.val * (u q) ^ l.val := by
      intro i
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (lineBasisPoly_natDegree_le i.val) i.isLt),
          ← Fin.sum_univ_eq_sum_range]
    simp_rw [hexp, remLineCoeff, map_sum, map_mul, MvPolynomial.eval_C]
    calc ∑ i : Fin n, (∑ l : Fin n, (lineBasisPoly K i.val).coeff l.val * (u q) ^ l.val) *
            (∑ j : Fin n, Cinv i j * MvPolynomial.eval u (remPoly K n d (lineBasisPoly K d) j))
        = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
            (lineBasisPoly K i.val).coeff l.val * (u q) ^ l.val *
              (Cinv i j * MvPolynomial.eval u (remPoly K n d (lineBasisPoly K d) j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
      _ = ∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            (lineBasisPoly K i.val).coeff l.val * (u q) ^ l.val *
              (Cinv i j * MvPolynomial.eval u (remPoly K n d (lineBasisPoly K d) j)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ j : Fin n, (∑ l : Fin n, (∑ i : Fin n, (lineBasisPoly K i.val).coeff l.val * Cinv i j) *
            (u q) ^ l.val) * MvPolynomial.eval u (remPoly K n d (lineBasisPoly K d) j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin n, MvPolynomial.eval u (remPoly K n d (lineBasisPoly K d) j) * (u q) ^ j.val := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcollapse : ∑ l : Fin n,
              (∑ i : Fin n, (lineBasisPoly K i.val).coeff l.val * Cinv i j) * (u q) ^ l.val =
              (u q) ^ j.val := by
            simp_rw [hCinv]
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj; simp [hlj]
            · intro hm; exact absurd (Finset.mem_univ j) hm
          rw [hcollapse, mul_comm]
      _ = (lineBasisPoly K d).eval (u q) :=
          remPoly_eval_eq n d hn (lineBasisPoly K d) (lineBasisPoly_natDegree_le d) u q
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]

/-! ## 2×2 Block-upper-triangular determinant nonvanishing -/

theorem block_upper2_det_ne_zero {K : Type*} [CommRing K] [NoZeroDivisors K]
    {n₁ n₂ : ℕ} (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) K)
    (h21 : ∀ (i : Fin n₂) (j : Fin n₁), M (Sum.inr i) (Sum.inl j) = 0)
    (hd1 : (Matrix.submatrix M Sum.inl Sum.inl).det ≠ 0)
    (hd2 : (Matrix.submatrix M Sum.inr Sum.inr).det ≠ 0) :
    M.det ≠ 0 := by
  have hM : M = Matrix.fromBlocks
      (Matrix.submatrix M Sum.inl Sum.inl) (Matrix.submatrix M Sum.inl Sum.inr)
      0 (Matrix.submatrix M Sum.inr Sum.inr) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, h21]
  rw [hM, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hd1 hd2

/-! ## Heterogeneous-side Schwartz-Zippel box and 2-block lemmas over any Field -/

/-- Schwartz-Zippel over a product box `Fintype.piFinset S` with heterogeneous side lengths
satisfying `∀ i, N ≤ (S i).card`. -/
theorem sz_box_ge {K : Type*} [Field K] [DecidableEq K] :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) K), P ≠ 0 →
      ∀ (S : Fin n → Finset K) (N : ℕ), (∀ i, N ≤ (S i).card) →
        ((Fintype.piFinset S).filter (fun x => MvPolynomial.eval x P = 0)).card * N ≤
          P.totalDegree * (Fintype.piFinset S).card := by
  intro n
  induction n with
  | zero =>
    intro P hP S N _
    have hP0 : MvPolynomial.eval (Fin.elim0 : Fin 0 → K) P ≠ 0 := by
      have hconst : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
        ext m
        have hm : m = 0 := by ext i; exact i.elim0
        subst hm; rw [MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.constantCoeff_eq]
      rw [hconst, MvPolynomial.eval_C]
      intro h0; rw [h0, map_zero] at hconst; exact hP hconst
    have hempty : (Fintype.piFinset S).filter (fun x => MvPolynomial.eval x P = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      have hx : x = Fin.elim0 := funext fun i => i.elim0
      rw [hx]; exact hP0
    rw [hempty]; simp
  | succ n ih =>
    intro P hP S N hN
    -- Decompose `MvPolynomial (Fin (n + 1)) K` as `Polynomial (MvPolynomial (Fin n) K)` in var 0.
    let e := MvPolynomial.finSuccEquiv K n
    let Q : Polynomial (MvPolynomial (Fin n) K) := e P
    have hQ : Q ≠ 0 := fun h => hP (e.injective (by simpa [Q] using h))
    let k := Q.natDegree
    let lead : MvPolynomial (Fin n) K := Q.coeff k
    have hlead : lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hdeg_split : lead.totalDegree + k ≤ P.totalDegree := by
      -- For every monomial `m ∈ lead.support`, `Finsupp.cons k m ∈ P.support`.
      have hmem_cons : ∀ m ∈ lead.support, Finsupp.cons k m ∈ P.support := by
        intro m hm
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        have hcc := MvPolynomial.finSuccEquiv_coeff_coeff (R := K) (n := n) (f := P) (i := k) (m := m)
        simpa [Q, e, lead, hcc] using hm
      have hle_sup : lead.totalDegree ≤ P.totalDegree - k := by
        rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
        intro m hm
        have hle := MvPolynomial.le_totalDegree (hmem_cons m hm)
        simp only [Finsupp.sum_cons] at hle
        omega
      have hk_le : k ≤ P.totalDegree := by
        obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hlead
        have hle := MvPolynomial.le_totalDegree (hmem_cons m hm)
        simp only [Finsupp.sum_cons] at hle
        omega
      omega
    let S' : Fin n → Finset K := fun i => S i.succ
    have hN' : ∀ i : Fin n, N ≤ (S' i).card := fun i => hN i.succ
    -- Equiv `piFinset S ≃ S 0 × piFinset S'`
    let emb : S 0 × Fintype.piFinset S' ↪ Fin (n + 1) → K :=
      ⟨fun p => Fin.cons p.1.1 p.2.1, fun p₁ p₂ h => by
        have h0 : p₁.1.1 = p₂.1.1 := by simpa using congrFun h 0
        have ht : p₁.2.1 = p₂.2.1 := funext fun i => by simpa using congrFun h i.succ
        exact Prod.ext (Subtype.ext h0) (Subtype.ext ht)⟩
    have hcard_box : (Fintype.piFinset S).card = (S 0).card * (Fintype.piFinset S').card := by
      rw [Fintype.card_piFinset, Fintype.card_piFinset, Fin.prod_univ_succ]
    have hcard_filt : ((Fintype.piFinset S).filter (fun x => MvPolynomial.eval x P = 0)).card =
        ∑ y ∈ Fintype.piFinset S',
          ((S 0).filter (fun a => MvPolynomial.eval (Fin.cons a y) P = 0)).card := by
      have hbij : ((Fintype.piFinset S).filter (fun x => MvPolynomial.eval x P = 0)).card =
          ((Fintype.piFinset S').biUnion fun y =>
            ((S 0).filter (fun a => MvPolynomial.eval (Fin.cons a y) P = 0)).image
              (fun a : K => (Fin.cons a y : Fin (n + 1) → K))).card := by
        congr 1; ext x
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · intro ⟨hx, hev⟩
          have hcons : Fin.cons (x 0) (fun i => x i.succ) = x := Fin.cons_self_tail x
          refine ⟨fun i => x i.succ, fun i => hx i.succ, x 0, ⟨hx 0, ?_⟩, hcons⟩
          rw [hcons]; exact hev
        · rintro ⟨y, hy, a, ⟨ha, hev⟩, rfl⟩
          refine ⟨fun i => ?_, hev⟩
          cases i using Fin.cases with
          | zero => exact ha
          | succ j => exact hy j
      rw [hbij, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.card_image_of_injective]
        intro a₁ a₂ h; simpa using congrFun h 0
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_image] at hx₁ hx₂
        obtain ⟨a₁, _, rfl⟩ := hx₁
        obtain ⟨a₂, _, heq⟩ := hx₂
        apply hne; funext i; simpa using congrFun heq.symm i.succ
    rw [hcard_filt, hcard_box]
    -- Split sum over `y ∈ piFinset S'` into `eval y lead = 0` vs `eval y lead ≠ 0`.
    rw [← Finset.sum_filter_add_sum_filter_not (Fintype.piFinset S') (fun y => MvPolynomial.eval y lead = 0),
        add_mul]
    have hbad : (∑ y ∈ (Fintype.piFinset S').filter (fun y => MvPolynomial.eval y lead = 0),
        ((S 0).filter (fun a => MvPolynomial.eval (Fin.cons a y) P = 0)).card) * N ≤
        lead.totalDegree * ((S 0).card * (Fintype.piFinset S').card) := by
      have h1 : ∑ y ∈ (Fintype.piFinset S').filter (fun y => MvPolynomial.eval y lead = 0),
          ((S 0).filter (fun a => MvPolynomial.eval (Fin.cons a y) P = 0)).card ≤
          ((Fintype.piFinset S').filter (fun y => MvPolynomial.eval y lead = 0)).card * (S 0).card := by
        calc _ ≤ ∑ _y ∈ (Fintype.piFinset S').filter (fun y => MvPolynomial.eval y lead = 0), (S 0).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      have hih := ih lead hlead S' N hN'
      calc _ ≤ (((Fintype.piFinset S').filter (fun y => MvPolynomial.eval y lead = 0)).card * (S 0).card) * N :=
            Nat.mul_le_mul_right N h1
        _ = (S 0).card * (((Fintype.piFinset S').filter (fun y => MvPolynomial.eval y lead = 0)).card * N) := by ring
        _ ≤ (S 0).card * (lead.totalDegree * (Fintype.piFinset S').card) := Nat.mul_le_mul_left _ hih
        _ = lead.totalDegree * ((S 0).card * (Fintype.piFinset S').card) := by ring
    have hgood : (∑ y ∈ (Fintype.piFinset S').filter (fun y => ¬ MvPolynomial.eval y lead = 0),
        ((S 0).filter (fun a => MvPolynomial.eval (Fin.cons a y) P = 0)).card) * N ≤
        k * ((S 0).card * (Fintype.piFinset S').card) := by
      have hroot : ∀ y ∈ (Fintype.piFinset S').filter (fun y => ¬ MvPolynomial.eval y lead = 0),
          ((S 0).filter (fun a => MvPolynomial.eval (Fin.cons a y) P = 0)).card ≤ k := by
        intro y hy
        rw [Finset.mem_filter] at hy
        let Py : Polynomial K := Q.map (MvPolynomial.eval y)
        have hPy_ne : Py ≠ 0 := by
          intro h0
          have hc : Py.coeff k = 0 := by rw [h0]; simp
          rw [Polynomial.coeff_map] at hc
          exact hy.2 hc
        have hPy_deg : Py.natDegree ≤ k := Polynomial.natDegree_map_le
        have hsub : ((S 0).filter (fun a => MvPolynomial.eval (Fin.cons a y) P = 0)).val ⊆ Py.roots := by
          intro a ha
          rw [Finset.mem_val, Finset.mem_filter] at ha
          rw [Polynomial.mem_roots hPy_ne, Polynomial.IsRoot.def]
          have hev : Polynomial.eval a Py = MvPolynomial.eval (Fin.cons a y) P := by
            simpa [Py, Q, e] using (MvPolynomial.eval_eq_eval_mv_eval' y a P).symm
          rw [hev, ha.2]
        have hle : ((S 0).filter (fun a => MvPolynomial.eval (Fin.cons a y) P = 0)).card ≤ Py.roots.card := by
          exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
        exact hle.trans ((Polynomial.card_roots' Py).trans hPy_deg)
      have h1 : ∑ y ∈ (Fintype.piFinset S').filter (fun y => ¬ MvPolynomial.eval y lead = 0),
          ((S 0).filter (fun a => MvPolynomial.eval (Fin.cons a y) P = 0)).card ≤
          (Fintype.piFinset S').card * k := by
        calc _ ≤ ∑ _y ∈ (Fintype.piFinset S').filter (fun y => ¬ MvPolynomial.eval y lead = 0), k :=
              Finset.sum_le_sum hroot
          _ = ((Fintype.piFinset S').filter (fun y => ¬ MvPolynomial.eval y lead = 0)).card * k := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (Fintype.piFinset S').card * k :=
              Nat.mul_le_mul_right k (Finset.card_filter_le _ _)
      have hN0 : N ≤ (S 0).card := hN 0
      calc _ ≤ ((Fintype.piFinset S').card * k) * N := Nat.mul_le_mul_right N h1
        _ = k * (N * (Fintype.piFinset S').card) := by ring
        _ ≤ k * ((S 0).card * (Fintype.piFinset S').card) :=
            Nat.mul_le_mul_left k (Nat.mul_le_mul_right _ hN0)
    calc _ ≤ lead.totalDegree * ((S 0).card * (Fintype.piFinset S').card) +
            k * ((S 0).card * (Fintype.piFinset S').card) := add_le_add hbad hgood
      _ = (lead.totalDegree + k) * ((S 0).card * (Fintype.piFinset S').card) := by ring
      _ ≤ P.totalDegree * ((S 0).card * (Fintype.piFinset S').card) :=
          Nat.mul_le_mul_right _ hdeg_split

/-- Heterogeneous 2-block Schwartz-Zippel over `Fin m ⊕ Fin n`: if `P ≠ 0` has left-block degree
`≤ d₁` and right-block degree `≤ d₂`, and side lengths satisfy `∀ i, N₁ ≤ |S₁ i|` and
`∀ j, N₂ ≤ |S₂ j|`, then the zero-set count satisfies
`card * N₁ * N₂ ≤ (d₁ * N₂ + d₂ * N₁) * |piFinset S₁| * |piFinset S₂|`. -/
theorem sz_two_block_ge {K : Type*} [Field K] [DecidableEq K]
    {m n : ℕ} (P : MvPolynomial (Fin m ⊕ Fin n) K) (hP : P ≠ 0)
    (d₁ d₂ : ℕ)
    (hd₁ : ∀ (b : Fin n → K),
      (MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (b j))) P).totalDegree ≤ d₁)
    (hd₂ : ∀ (α : Fin m →₀ ℕ), ((MvPolynomial.sumRingEquiv K (Fin m) (Fin n) P).coeff α).totalDegree ≤ d₂)
    (S₁ : Fin m → Finset K) (S₂ : Fin n → Finset K) (N₁ N₂ : ℕ)
    (hN₁ : ∀ i, N₁ ≤ (S₁ i).card) (hN₂ : ∀ j, N₂ ≤ (S₂ j).card) :
    (((Fintype.piFinset S₁) ×ˢ (Fintype.piFinset S₂)).filter
        (fun p => MvPolynomial.eval (Sum.elim p.1 p.2) P = 0)).card * (N₁ * N₂) ≤
      (d₁ * N₂ + d₂ * N₁) * ((Fintype.piFinset S₁).card * (Fintype.piFinset S₂).card) := by
  let Q := MvPolynomial.sumRingEquiv K (Fin m) (Fin n) P
  have hQ : Q ≠ 0 := fun h => hP ((MvPolynomial.sumRingEquiv K (Fin m) (Fin n)).injective (by simpa [Q] using h))
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hQ
  let R : MvPolynomial (Fin n) K := Q.coeff α
  have hR : R ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  have hcard : (((Fintype.piFinset S₁) ×ˢ (Fintype.piFinset S₂)).filter
        (fun p => MvPolynomial.eval (Sum.elim p.1 p.2) P = 0)).card =
      ∑ b ∈ Fintype.piFinset S₂,
        ((Fintype.piFinset S₁).filter (fun a => MvPolynomial.eval (Sum.elim a b) P = 0)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_filter]
  rw [hcard, ← Finset.sum_filter_add_sum_filter_not (Fintype.piFinset S₂)
        (fun b => MvPolynomial.eval b R = 0), add_mul]
  have hbad : (∑ b ∈ (Fintype.piFinset S₂).filter (fun b => MvPolynomial.eval b R = 0),
        ((Fintype.piFinset S₁).filter (fun a => MvPolynomial.eval (Sum.elim a b) P = 0)).card) * (N₁ * N₂) ≤
      (d₂ * N₁) * ((Fintype.piFinset S₁).card * (Fintype.piFinset S₂).card) := by
    have h1 : ∑ b ∈ (Fintype.piFinset S₂).filter (fun b => MvPolynomial.eval b R = 0),
        ((Fintype.piFinset S₁).filter (fun a => MvPolynomial.eval (Sum.elim a b) P = 0)).card ≤
        ((Fintype.piFinset S₂).filter (fun b => MvPolynomial.eval b R = 0)).card * (Fintype.piFinset S₁).card := by
      calc _ ≤ ∑ _b ∈ (Fintype.piFinset S₂).filter (fun b => MvPolynomial.eval b R = 0),
            (Fintype.piFinset S₁).card := Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have hsz := sz_box_ge R hR S₂ N₂ hN₂
    calc _ ≤ (((Fintype.piFinset S₂).filter (fun b => MvPolynomial.eval b R = 0)).card *
            (Fintype.piFinset S₁).card) * (N₁ * N₂) := Nat.mul_le_mul_right _ h1
      _ = N₁ * (Fintype.piFinset S₁).card *
            (((Fintype.piFinset S₂).filter (fun b => MvPolynomial.eval b R = 0)).card * N₂) := by ring
      _ ≤ N₁ * (Fintype.piFinset S₁).card * (R.totalDegree * (Fintype.piFinset S₂).card) :=
            Nat.mul_le_mul_left _ hsz
      _ = R.totalDegree * N₁ * ((Fintype.piFinset S₁).card * (Fintype.piFinset S₂).card) := by ring
      _ ≤ (d₂ * N₁) * ((Fintype.piFinset S₁).card * (Fintype.piFinset S₂).card) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hd₂ α))
  have hgood : (∑ b ∈ (Fintype.piFinset S₂).filter (fun b => ¬ MvPolynomial.eval b R = 0),
        ((Fintype.piFinset S₁).filter (fun a => MvPolynomial.eval (Sum.elim a b) P = 0)).card) * (N₁ * N₂) ≤
      (d₁ * N₂) * ((Fintype.piFinset S₁).card * (Fintype.piFinset S₂).card) := by
    have hterm : ∀ b ∈ (Fintype.piFinset S₂).filter (fun b => ¬ MvPolynomial.eval b R = 0),
        ((Fintype.piFinset S₁).filter (fun a => MvPolynomial.eval (Sum.elim a b) P = 0)).card * N₁ ≤
          d₁ * (Fintype.piFinset S₁).card := by
      intro b hb
      rw [Finset.mem_filter] at hb
      let Pb : MvPolynomial (Fin m) K :=
        MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (b j))) P
      have hPb_eq : Pb = MvPolynomial.map (MvPolynomial.eval b) Q := by
        have hhom : MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (b j))) =
            (MvPolynomial.map (MvPolynomial.eval b)).comp
              (MvPolynomial.sumRingEquiv K (Fin m) (Fin n)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [MvPolynomial.sumRingEquiv_C]
          · intro v; cases v <;> simp [MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.sumRingEquiv_X_inr]
        exact congrFun (congrArg DFunLike.coe hhom) P
      have hPb_ne : Pb ≠ 0 := by
        intro h0
        have hc : Pb.coeff α = 0 := by rw [h0]; simp
        rw [hPb_eq, MvPolynomial.coeff_map] at hc
        exact hb.2 hc
      have hev_eq : ∀ a : Fin m → K, MvPolynomial.eval (Sum.elim a b) P = MvPolynomial.eval a Pb := by
        intro a
        have hhom : MvPolynomial.eval (Sum.elim a b) =
            (MvPolynomial.eval a).comp
              (MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (b j)))) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro v; cases v <;> simp
        exact congrFun (congrArg DFunLike.coe hhom) P
      simp_rw [hev_eq]
      exact (sz_box_ge Pb hPb_ne S₁ N₁ hN₁).trans (Nat.mul_le_mul_right _ (hd₁ b))
    calc (∑ b ∈ (Fintype.piFinset S₂).filter (fun b => ¬ MvPolynomial.eval b R = 0),
            ((Fintype.piFinset S₁).filter (fun a => MvPolynomial.eval (Sum.elim a b) P = 0)).card) * (N₁ * N₂)
        = (∑ b ∈ (Fintype.piFinset S₂).filter (fun b => ¬ MvPolynomial.eval b R = 0),
            ((Fintype.piFinset S₁).filter (fun a => MvPolynomial.eval (Sum.elim a b) P = 0)).card * N₁) * N₂ := by
          rw [← Finset.sum_mul, mul_assoc]
      _ ≤ (∑ _b ∈ (Fintype.piFinset S₂).filter (fun b => ¬ MvPolynomial.eval b R = 0),
            d₁ * (Fintype.piFinset S₁).card) * N₂ :=
          Nat.mul_le_mul_right N₂ (Finset.sum_le_sum hterm)
      _ = ((Fintype.piFinset S₂).filter (fun b => ¬ MvPolynomial.eval b R = 0)).card *
            (d₁ * (Fintype.piFinset S₁).card) * N₂ := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Fintype.piFinset S₂).card * (d₁ * (Fintype.piFinset S₁).card) * N₂ :=
          Nat.mul_le_mul_right N₂ (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
      _ = (d₁ * N₂) * ((Fintype.piFinset S₁).card * (Fintype.piFinset S₂).card) := by ring
  calc _ ≤ (d₂ * N₁) * ((Fintype.piFinset S₁).card * (Fintype.piFinset S₂).card) +
          (d₁ * N₂) * ((Fintype.piFinset S₁).card * (Fintype.piFinset S₂).card) := add_le_add hbad hgood
    _ = (d₁ * N₂ + d₂ * N₁) * ((Fintype.piFinset S₁).card * (Fintype.piFinset S₂).card) := by ring

/-! ## Separate Left/Right Block Degree Bounds for `sz_two_block_ge` -/

/-- `LeftDegLe d₁ P` means every monomial in `P` has total degree `≤ d₁` in the `Fin m` variables. -/
def LeftDegLe {K : Type*} [CommRing K] {m n : ℕ} (d₁ : ℕ) (P : MvPolynomial (Fin m ⊕ Fin n) K) : Prop :=
  ∀ s ∈ P.support, ∑ i : Fin m, s (Sum.inl i) ≤ d₁

/-- `RightDegLe d₂ P` means every monomial in `P` has total degree `≤ d₂` in the `Fin n` variables. -/
def RightDegLe {K : Type*} [CommRing K] {m n : ℕ} (d₂ : ℕ) (P : MvPolynomial (Fin m ⊕ Fin n) K) : Prop :=
  ∀ s ∈ P.support, ∑ j : Fin n, s (Sum.inr j) ≤ d₂

theorem leftDegLe_mono {K : Type*} [CommRing K] {m n d₁ d₁' : ℕ}
    {P : MvPolynomial (Fin m ⊕ Fin n) K} (h : LeftDegLe d₁ P) (hle : d₁ ≤ d₁') :
    LeftDegLe d₁' P := fun s hs => (h s hs).trans hle

theorem rightDegLe_mono {K : Type*} [CommRing K] {m n d₂ d₂' : ℕ}
    {P : MvPolynomial (Fin m ⊕ Fin n) K} (h : RightDegLe d₂ P) (hle : d₂ ≤ d₂') :
    RightDegLe d₂' P := fun s hs => (h s hs).trans hle

theorem leftDegLe_zero {K : Type*} [CommRing K] {m n : ℕ} :
    LeftDegLe 0 (0 : MvPolynomial (Fin m ⊕ Fin n) K) := by
  intro s hs; simp at hs

theorem rightDegLe_zero {K : Type*} [CommRing K] {m n : ℕ} :
    RightDegLe 0 (0 : MvPolynomial (Fin m ⊕ Fin n) K) := by
  intro s hs; simp at hs

theorem leftDegLe_C {K : Type*} [CommRing K] {m n : ℕ} (c : K) :
    LeftDegLe 0 (MvPolynomial.C c : MvPolynomial (Fin m ⊕ Fin n) K) := by
  intro s hs
  rw [MvPolynomial.C_apply] at hs
  have hs0 : s = 0 := by simpa using MvPolynomial.support_monomial_subset hs
  subst hs0; simp

theorem rightDegLe_C {K : Type*} [CommRing K] {m n : ℕ} (c : K) :
    RightDegLe 0 (MvPolynomial.C c : MvPolynomial (Fin m ⊕ Fin n) K) := by
  intro s hs
  rw [MvPolynomial.C_apply] at hs
  have hs0 : s = 0 := by simpa using MvPolynomial.support_monomial_subset hs
  subst hs0; simp

theorem leftDegLe_add {K : Type*} [CommRing K] {m n d₁ d₁' : ℕ}
    {P Q : MvPolynomial (Fin m ⊕ Fin n) K} (hP : LeftDegLe d₁ P) (hQ : LeftDegLe d₁' Q) :
    LeftDegLe (max d₁ d₁') (P + Q) := by
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h2
  · exact (hP s h1).trans (le_max_left _ _)
  · exact (hQ s h2).trans (le_max_right _ _)

theorem rightDegLe_add {K : Type*} [CommRing K] {m n d₂ d₂' : ℕ}
    {P Q : MvPolynomial (Fin m ⊕ Fin n) K} (hP : RightDegLe d₂ P) (hQ : RightDegLe d₂' Q) :
    RightDegLe (max d₂ d₂') (P + Q) := by
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h2
  · exact (hP s h1).trans (le_max_left _ _)
  · exact (hQ s h2).trans (le_max_right _ _)

theorem leftDegLe_neg {K : Type*} [CommRing K] {m n d₁ : ℕ}
    {P : MvPolynomial (Fin m ⊕ Fin n) K} (hP : LeftDegLe d₁ P) : LeftDegLe d₁ (-P) := by
  intro s hs; rw [MvPolynomial.support_neg] at hs; exact hP s hs

theorem rightDegLe_neg {K : Type*} [CommRing K] {m n d₂ : ℕ}
    {P : MvPolynomial (Fin m ⊕ Fin n) K} (hP : RightDegLe d₂ P) : RightDegLe d₂ (-P) := by
  intro s hs; rw [MvPolynomial.support_neg] at hs; exact hP s hs

theorem leftDegLe_sub {K : Type*} [CommRing K] {m n d₁ d₁' : ℕ}
    {P Q : MvPolynomial (Fin m ⊕ Fin n) K} (hP : LeftDegLe d₁ P) (hQ : LeftDegLe d₁' Q) :
    LeftDegLe (max d₁ d₁') (P - Q) := by
  rw [sub_eq_add_neg]; exact leftDegLe_add hP (leftDegLe_neg hQ)

theorem rightDegLe_sub {K : Type*} [CommRing K] {m n d₂ d₂' : ℕ}
    {P Q : MvPolynomial (Fin m ⊕ Fin n) K} (hP : RightDegLe d₂ P) (hQ : RightDegLe d₂' Q) :
    RightDegLe (max d₂ d₂') (P - Q) := by
  rw [sub_eq_add_neg]; exact rightDegLe_add hP (rightDegLe_neg hQ)

theorem leftDegLe_mul {K : Type*} [CommRing K] {m n d₁ d₁' : ℕ}
    {P Q : MvPolynomial (Fin m ⊕ Fin n) K} (hP : LeftDegLe d₁ P) (hQ : LeftDegLe d₁' Q) :
    LeftDegLe (d₁ + d₁') (P * Q) := by
  intro s hs
  have hmem := MvPolynomial.support_mul P Q hs
  rw [Finset.mem_add] at hmem
  obtain ⟨a, ha, b, hb, rfl⟩ := hmem
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  exact Nat.add_le_add (hP a ha) (hQ b hb)

theorem rightDegLe_mul {K : Type*} [CommRing K] {m n d₂ d₂' : ℕ}
    {P Q : MvPolynomial (Fin m ⊕ Fin n) K} (hP : RightDegLe d₂ P) (hQ : RightDegLe d₂' Q) :
    RightDegLe (d₂ + d₂') (P * Q) := by
  intro s hs
  have hmem := MvPolynomial.support_mul P Q hs
  rw [Finset.mem_add] at hmem
  obtain ⟨a, ha, b, hb, rfl⟩ := hmem
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  exact Nat.add_le_add (hP a ha) (hQ b hb)

theorem leftDegLe_sum {K ι : Type*} [CommRing K] {m n d₁ : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m ⊕ Fin n) K)
    (h : ∀ i ∈ s, LeftDegLe d₁ (f i)) : LeftDegLe d₁ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact leftDegLe_mono leftDegLe_zero (Nat.zero_le _)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := leftDegLe_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [max_self] using h1

theorem rightDegLe_sum {K ι : Type*} [CommRing K] {m n d₂ : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m ⊕ Fin n) K)
    (h : ∀ i ∈ s, RightDegLe d₂ (f i)) : RightDegLe d₂ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact rightDegLe_mono rightDegLe_zero (Nat.zero_le _)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := rightDegLe_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [max_self] using h1

theorem leftDegLe_prod {K ι : Type*} [CommRing K] {m n : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m ⊕ Fin n) K) (d : ι → ℕ)
    (h : ∀ i ∈ s, LeftDegLe (d i) (f i)) : LeftDegLe (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact leftDegLe_C 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact leftDegLe_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem rightDegLe_prod {K ι : Type*} [CommRing K] {m n : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m ⊕ Fin n) K) (d : ι → ℕ)
    (h : ∀ i ∈ s, RightDegLe (d i) (f i)) : RightDegLe (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact rightDegLe_C 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact rightDegLe_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem leftDegLe_monomial {K : Type*} [CommRing K] {m n : ℕ}
    (s : (Fin m ⊕ Fin n) →₀ ℕ) (c : K) (d₁ : ℕ) (hs : ∑ i : Fin m, s (Sum.inl i) ≤ d₁) :
    LeftDegLe d₁ (MvPolynomial.monomial s c) := by
  intro t ht
  have hts : t = s := by
    have := MvPolynomial.support_monomial_subset ht
    simpa using this
  subst hts; exact hs

theorem rightDegLe_monomial {K : Type*} [CommRing K] {m n : ℕ}
    (s : (Fin m ⊕ Fin n) →₀ ℕ) (c : K) (d₂ : ℕ) (hs : ∑ j : Fin n, s (Sum.inr j) ≤ d₂) :
    RightDegLe d₂ (MvPolynomial.monomial s c) := by
  intro t ht
  have hts : t = s := by
    have := MvPolynomial.support_monomial_subset ht
    simpa using this
  subst hts; exact hs

theorem leftDegLe_rename_inl {K : Type*} [CommRing K] {m n : ℕ}
    (p : MvPolynomial (Fin m) K) :
    LeftDegLe p.totalDegree (MvPolynomial.rename (Sum.inl : Fin m → Fin m ⊕ Fin n) p) := by
  have hr : MvPolynomial.rename (Sum.inl : Fin m → Fin m ⊕ Fin n) p =
      ∑ d ∈ p.support, MvPolynomial.rename Sum.inl (MvPolynomial.monomial d (p.coeff d)) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
  rw [hr]
  refine leftDegLe_sum _ _ fun d hd => ?_
  rw [MvPolynomial.rename_monomial]
  refine leftDegLe_monomial _ _ _ ?_
  have h1 : ∀ i : Fin m, Finsupp.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin n) d (Sum.inl i) = d i := by
    intro i
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  simp_rw [h1]
  have hsum : ∑ i : Fin m, d i = d.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hsum]
  exact MvPolynomial.le_totalDegree hd

theorem rightDegLe_rename_inl {K : Type*} [CommRing K] {m n : ℕ}
    (p : MvPolynomial (Fin m) K) :
    RightDegLe 0 (MvPolynomial.rename (Sum.inl : Fin m → Fin m ⊕ Fin n) p) := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine rightDegLe_sum _ _ fun d _ => ?_
  rw [MvPolynomial.rename_monomial]
  refine rightDegLe_monomial _ _ _ ?_
  have h0 : ∀ j : Fin n, Finsupp.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin n) d (Sum.inr j) = 0 := by
    intro j
    refine Finsupp.mapDomain_of_notMem_range d (Sum.inr j) ?_
    rintro ⟨i, hi⟩; exact Sum.inl_ne_inr hi
  simp [h0]

theorem leftDegLe_rename_inr {K : Type*} [CommRing K] {m n : ℕ}
    (p : MvPolynomial (Fin n) K) :
    LeftDegLe 0 (MvPolynomial.rename (Sum.inr : Fin n → Fin m ⊕ Fin n) p) := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine leftDegLe_sum _ _ fun d _ => ?_
  rw [MvPolynomial.rename_monomial]
  refine leftDegLe_monomial _ _ _ ?_
  have h0 : ∀ i : Fin m, Finsupp.mapDomain (Sum.inr : Fin n → Fin m ⊕ Fin n) d (Sum.inl i) = 0 := by
    intro i
    refine Finsupp.mapDomain_of_notMem_range d (Sum.inl i) ?_
    rintro ⟨j, hj⟩; exact Sum.inr_ne_inl hj
  simp [h0]

theorem rightDegLe_rename_inr {K : Type*} [CommRing K] {m n : ℕ}
    (p : MvPolynomial (Fin n) K) :
    RightDegLe p.totalDegree (MvPolynomial.rename (Sum.inr : Fin n → Fin m ⊕ Fin n) p) := by
  have hr : MvPolynomial.rename (Sum.inr : Fin n → Fin m ⊕ Fin n) p =
      ∑ d ∈ p.support, MvPolynomial.rename Sum.inr (MvPolynomial.monomial d (p.coeff d)) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
  rw [hr]
  refine rightDegLe_sum _ _ fun d hd => ?_
  rw [MvPolynomial.rename_monomial]
  refine rightDegLe_monomial _ _ _ ?_
  have h1 : ∀ j : Fin n, Finsupp.mapDomain (Sum.inr : Fin n → Fin m ⊕ Fin n) d (Sum.inr j) = d j := by
    intro j
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  simp_rw [h1]
  have hsum : ∑ j : Fin n, d j = d.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hsum]
  exact MvPolynomial.le_totalDegree hd

theorem leftDegLe_zsmul {K : Type*} [CommRing K] {m n d₁ : ℕ}
    (z : ℤ) {P : MvPolynomial (Fin m ⊕ Fin n) K} (hP : LeftDegLe d₁ P) :
    LeftDegLe d₁ (z • P) := by
  rw [zsmul_eq_mul]
  have h := leftDegLe_mul (leftDegLe_C (m := m) (n := n) (z : K)) hP
  simpa using h

theorem rightDegLe_zsmul {K : Type*} [CommRing K] {m n d₂ : ℕ}
    (z : ℤ) {P : MvPolynomial (Fin m ⊕ Fin n) K} (hP : RightDegLe d₂ P) :
    RightDegLe d₂ (z • P) := by
  rw [zsmul_eq_mul]
  have h := rightDegLe_mul (rightDegLe_C (m := m) (n := n) (z : K)) hP
  simpa using h

theorem leftDegLe_det {K : Type*} [CommRing K] {m n k : ℕ}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m ⊕ Fin n) K))
    (colDeg : Fin k → ℕ) (hM : ∀ i j, LeftDegLe (colDeg j) (M i j)) :
    LeftDegLe (∑ j : Fin k, colDeg j) M.det := by
  rw [Matrix.det_apply]
  refine leftDegLe_sum _ _ fun σ _ => ?_
  refine leftDegLe_zsmul _ ?_
  exact leftDegLe_prod Finset.univ (fun j => M (σ j) j) colDeg fun j _ => hM (σ j) j

theorem rightDegLe_det {K : Type*} [CommRing K] {m n k : ℕ}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m ⊕ Fin n) K))
    (colDeg : Fin k → ℕ) (hM : ∀ i j, RightDegLe (colDeg j) (M i j)) :
    RightDegLe (∑ j : Fin k, colDeg j) M.det := by
  rw [Matrix.det_apply]
  refine rightDegLe_sum _ _ fun σ _ => ?_
  refine rightDegLe_zsmul _ ?_
  exact rightDegLe_prod Finset.univ (fun j => M (σ j) j) colDeg fun j _ => hM (σ j) j

theorem leftDegLe_imp_eval_totalDegree {K : Type*} [CommRing K] {m n d₁ : ℕ}
    (P : MvPolynomial (Fin m ⊕ Fin n) K) (hP : LeftDegLe d₁ P) (b : Fin n → K) :
    (MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (b j))) P).totalDegree ≤ d₁ := by
  rw [MvPolynomial.as_sum P, map_sum]
  refine totalDegree_sum_le' _ _ _ fun s hs => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (s.prod fun v e => Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (b j)) v ^ e).totalDegree ≤
      ∑ i : Fin m, s (Sum.inl i) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hsplit : (∏ v : Fin m ⊕ Fin n, Sum.elim (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K)
          (fun j => MvPolynomial.C (b j)) v ^ s v) =
        (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) K) ^ s (Sum.inl i)) *
        (∏ j : Fin n, (MvPolynomial.C (b j) : MvPolynomial (Fin m) K) ^ s (Sum.inr j)) :=
      Fintype.prod_sum_type _
    rw [hsplit]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hR0 : (∏ j : Fin n, (MvPolynomial.C (b j) : MvPolynomial (Fin m) K) ^ s (Sum.inr j)).totalDegree ≤ 0 := by
      have hC : (∏ j : Fin n, (MvPolynomial.C (b j) : MvPolynomial (Fin m) K) ^ s (Sum.inr j)) =
          MvPolynomial.C (∏ j : Fin n, b j ^ s (Sum.inr j)) := by
        simp [map_prod, map_pow]
      rw [hC, MvPolynomial.totalDegree_C]
    have hL : ∀ t : Finset (Fin m),
        (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin m) K) ^ s (Sum.inl i)).totalDegree ≤
          ∑ i ∈ t, s (Sum.inl i) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hXpow : ((MvPolynomial.X a : MvPolynomial (Fin m) K) ^ s (Sum.inl a)).totalDegree ≤ s (Sum.inl a) := by
          have h1 : (MvPolynomial.X a : MvPolynomial (Fin m) K).totalDegree ≤ 1 := by
            rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
          calc ((MvPolynomial.X a : MvPolynomial (Fin m) K) ^ s (Sum.inl a)).totalDegree
              ≤ s (Sum.inl a) * (MvPolynomial.X a : MvPolynomial (Fin m) K).totalDegree :=
                MvPolynomial.totalDegree_pow _ _
            _ ≤ s (Sum.inl a) * 1 := Nat.mul_le_mul_left _ h1
            _ = s (Sum.inl a) := mul_one _
        omega
    have := hL Finset.univ
    omega
  exact hprod.trans (hP s hs)

theorem rightDegLe_imp_sumRingEquiv_coeff_totalDegree {K : Type*} [CommRing K] {m n d₂ : ℕ}
    (P : MvPolynomial (Fin m ⊕ Fin n) K) (hP : RightDegLe d₂ P) (α : Fin m →₀ ℕ) :
    ((MvPolynomial.sumRingEquiv K (Fin m) (Fin n) P).coeff α).totalDegree ≤ d₂ := by
  rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
  refine totalDegree_sum_le' _ _ _ fun s hs => ?_
  let sL : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => s (Sum.inl i)
  let sR : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => s (Sum.inr j)
  have hsL : ∀ i : Fin m, sL i = s (Sum.inl i) := fun _ => rfl
  have hsR : ∀ j : Fin n, sR j = s (Sum.inr j) := fun _ => rfl
  have hmon : MvPolynomial.sumRingEquiv K (Fin m) (Fin n) (MvPolynomial.monomial s (P.coeff s)) =
      MvPolynomial.monomial sL (MvPolynomial.monomial sR (P.coeff s)) := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.sumRingEquiv_C,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, map_mul,
        map_prod, map_prod]
    simp_rw [map_pow, MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.sumRingEquiv_X_inr]
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp_rw [hsL, hsR, map_prod, map_pow]
    ring
  rw [hmon, MvPolynomial.coeff_monomial]
  split_ifs
  · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp_rw [hsR]
    exact hP s hs
  · simp

/-- Convenience wrapper for `sz_two_block_ge` taking `LeftDegLe d₁ P` and `RightDegLe d₂ P`. -/
theorem sz_two_block_deg {K : Type*} [Field K] [DecidableEq K]
    {m n : ℕ} (P : MvPolynomial (Fin m ⊕ Fin n) K) (hP : P ≠ 0)
    (d₁ d₂ : ℕ) (hd₁ : LeftDegLe d₁ P) (hd₂ : RightDegLe d₂ P)
    (S₁ : Fin m → Finset K) (S₂ : Fin n → Finset K) (N₁ N₂ : ℕ)
    (hN₁ : ∀ i, N₁ ≤ (S₁ i).card) (hN₂ : ∀ j, N₂ ≤ (S₂ j).card) :
    (((Fintype.piFinset S₁) ×ˢ (Fintype.piFinset S₂)).filter
        (fun p => MvPolynomial.eval (Sum.elim p.1 p.2) P = 0)).card * (N₁ * N₂) ≤
      (d₁ * N₂ + d₂ * N₁) * ((Fintype.piFinset S₁).card * (Fintype.piFinset S₂).card) :=
  sz_two_block_ge P hP d₁ d₂
    (leftDegLe_imp_eval_totalDegree P hd₁)
    (rightDegLe_imp_sumRingEquiv_coeff_totalDegree P hd₂)
    S₁ S₂ N₁ N₂ hN₁ hN₂

/-! ## Generic Field Identities (avoids unfolding concrete tower fields during `field_simp`/`ring`) -/

theorem homLineBasis_quot_field {K : Type*} [Field K] (a b : K) (hb : b ≠ 0) :
    (2 * a * a - b * b) / (b * b) = 2 * (a / b) * (a / b) - 1 := by
  field_simp [hb]

theorem circle_u_quot_field {K : Type*} [Field K] (tv : K) (hden : 1 + tv * tv ≠ 0) :
    (1 - 6 * (tv * tv) + tv * tv * (tv * tv)) / ((1 + tv * tv) * (1 + tv * tv)) =
      2 * ((1 - tv * tv) / (1 + tv * tv)) * ((1 - tv * tv) / (1 + tv * tv)) - 1 := by
  have h2 : (1 + tv * tv) * (1 + tv * tv) ≠ 0 := mul_ne_zero hden hden
  rw [div_eq_iff h2]
  have h1 : (2 * ((1 - tv * tv) / (1 + tv * tv)) * ((1 - tv * tv) / (1 + tv * tv)) - 1) *
      ((1 + tv * tv) * (1 + tv * tv)) =
      2 * ((1 - tv * tv) / (1 + tv * tv) * (1 + tv * tv)) *
          ((1 - tv * tv) / (1 + tv * tv) * (1 + tv * tv)) -
      (1 + tv * tv) * (1 + tv * tv) := by ring
  rw [h1, div_mul_cancel₀ _ hden]
  ring

theorem circle_fac_field {K : Type*} [Field K] (tv : K) (hden : 1 + tv * tv ≠ 0) (j : ℕ) :
    let d := 1 + tv * tv
    let zx := (1 - tv * tv) / d
    let zy := (2 * tv) / d
    (match j % 4 with
      | 0 => d * d
      | 1 => 2 * tv * d
      | 2 => (1 - tv * tv) * d
      | _ => 2 * tv * (1 - tv * tv)) =
    d ^ 2 * (match j % 4 with | 0 => 1 | 1 => zy | 2 => zx | _ => zx * zy) := by
  dsimp only
  have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> simp only [h]
  · ring
  · field_simp [hden]
  · field_simp [hden]
  · rw [sq, show (1 + tv * tv) * (1 + tv * tv) * ((1 - tv * tv) / (1 + tv * tv) * (2 * tv / (1 + tv * tv))) =
        ((1 - tv * tv) / (1 + tv * tv) * (1 + tv * tv)) * (2 * tv / (1 + tv * tv) * (1 + tv * tv)) by ring,
        div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
    ring

theorem lineBasis_interp_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    (u : Fin n → K) (hu : Function.Injective u)
    (Cinv : Matrix (Fin n) (Fin n) K)
    (hCinv : ∀ j l : Fin n, ∑ i : Fin n, (lineBasisPoly K i.val).coeff l.val * Cinv i j =
      if l = j then 1 else 0) :
    (Matrix.of fun q i : Fin n => (lineBasisPoly K i.val).eval (u q)).det ≠ 0 := by
  let V : Matrix (Fin n) (Fin n) K := Matrix.vandermonde u
  let C : Matrix (Fin n) (Fin n) K := Matrix.of fun l i => (lineBasisPoly K i.val).coeff l.val
  have hprod : (Matrix.of fun q i : Fin n => (lineBasisPoly K i.val).eval (u q)) = V * C := by
    ext q i
    simp only [Matrix.of_apply, Matrix.mul_apply, V, C, Matrix.vandermonde_apply]
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (lineBasisPoly_natDegree_le i.val) i.isLt),
        ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hCdet : C.det ≠ 0 := by
    have hmul : C * Cinv = 1 := by
      ext l j
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hCinv j l
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact hu
  rw [hprod, Matrix.det_mul]
  exact mul_ne_zero hVdet hCdet

end AspisG35.TailGeneric
