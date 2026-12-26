import Sound.Reconstruction
import Geom.Group

/-!
# Concrete V2 Chebyshev-product bases, stereographic circle basis, and four-point inverses

This module defines the exact algebraic bases and fibre inverses used by the pinned Aspis V2
verifier (`basis.rs:8-49`, `fold.rs:15-39`, `f5w24_one_tx.rs:80-126,276-342,1029-1042`,
`f5w24_weights.rs:182-259`):

- `Dpoly K b` and `NpolyK K n j`: Chebyshev-product polynomials `D_0(X) = X`,
  `D_{b+1}(X) = 2 D_b(X)^2 - 1`, and `N_j(X) = ∏_{b ∈ bits(j)} D_b(X)` of exact degree `j`.
- `lastBasis K : Basis Tail K`: `N_0, …, N_63` (degree `≤ 63`).
- `lineBasis K : Basis Mid K`: `N_0, …, N_255` (degree `≤ 255`), satisfying
  `N_{4t+a}(X) = lanePoly K a * N_t(D_2(X))`.
- `circleBasis K : Basis IOP.Row K`: stereographically cleared circle basis polynomials
  `(1 + T^2)^512 * B_j((1 - T^2)/(1 + T^2), 2T/(1 + T^2))` of degree `≤ 1024`.
- `parityMap K : K[X] →ₗ[K] K`: alternating sum `∑_{m=0}^{512} (-1)^m P.coeff (2*m)`,
  which vanishes on `circleBasis` and cuts out the exact 1024-dimensional subspace inside `K[X]_{≤1024}`.
- `inv₀Equiv` and `inv₁Equiv`: exact four-point fibre inverse equivalences matching `fold::phi`
  (with the `(1 + t^2)^512` stereographic denominator absorbed) and `line_sums_half_g`.
-/

open Polynomial Finset
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Sound.Geom

open V2.Sound (M)
open V2.Sound.IOP

/-! ### Part 1: Chebyshev-product natural basis `D_b` and `N_j` -/

/-- Doubling polynomial `2 P^2 - 1`. -/
def dblPoly (K : Type) [Field K] (P : K[X]) : K[X] := C 2 * P ^ 2 - 1

/-- Iterated Chebyshev doubling polynomials `D_0 = X`, `D_{b+1} = 2 D_b^2 - 1`. -/
def Dpoly (K : Type) [Field K] : ℕ → K[X]
  | 0 => X
  | b + 1 => dblPoly K (Dpoly K b)

theorem Dpoly_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) (b : ℕ) :
    (Dpoly K₁ b).map f = Dpoly K₂ b := by
  induction b with
  | zero => simp [Dpoly]
  | succ b ih => simp [Dpoly, dblPoly, ih, map_ofNat]

theorem Dpoly_comp {K : Type} [Field K] (a b : ℕ) :
    (Dpoly K b).comp (Dpoly K a) = Dpoly K (a + b) := by
  induction b with
  | zero => simp [Dpoly]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp [Dpoly, dblPoly, ih]

theorem Dpoly_eval_succ {K : Type} [Field K] (b : ℕ) (x : K) :
    (Dpoly K (b + 1)).eval x = 2 * ((Dpoly K b).eval x) ^ 2 - 1 := by
  simp [Dpoly, dblPoly]

theorem Dpoly_deg_and_ne {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (b : ℕ) :
    (Dpoly K b).natDegree = 2 ^ b ∧ Dpoly K b ≠ 0 := by
  induction b with
  | zero => exact ⟨natDegree_X, X_ne_zero⟩
  | succ b ih =>
    obtain ⟨hdeg, hne⟩ := ih
    have hsq_deg : ((Dpoly K b) ^ 2).natDegree = 2 ^ (b + 1) := by
      rw [natDegree_pow, hdeg, pow_succ']
    have hmul_deg : (C 2 * (Dpoly K b) ^ 2).natDegree = 2 ^ (b + 1) := by
      rw [natDegree_C_mul h2, hsq_deg]
    have hpos : 0 < 2 ^ (b + 1) := pow_pos (by decide) _
    have hsub_deg : (dblPoly K (Dpoly K b)).natDegree = 2 ^ (b + 1) := by
      unfold dblPoly
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact hmul_deg
      · rw [natDegree_one, hmul_deg]; exact hpos
    refine ⟨hsub_deg, ?_⟩
    intro h0
    change dblPoly K (Dpoly K b) = 0 at h0
    rw [h0, natDegree_zero] at hsub_deg
    omega

theorem Dpoly_natDegree {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (b : ℕ) :
    (Dpoly K b).natDegree = 2 ^ b := (Dpoly_deg_and_ne h2 b).1

theorem Dpoly_ne_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (b : ℕ) :
    Dpoly K b ≠ 0 := (Dpoly_deg_and_ne h2 b).2

/-- Natural Chebyshev-product basis polynomial `N_j = ∏_{b < n, bit b of j} D_b`. -/
def NpolyK (K : Type) [Field K] (n j : ℕ) : K[X] :=
  ∏ b ∈ range n, if j.testBit b then Dpoly K b else 1

theorem NpolyK_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) (n j : ℕ) :
    (NpolyK K₁ n j).map f = NpolyK K₂ n j := by
  unfold NpolyK
  rw [Polynomial.map_prod]
  refine prod_congr rfl fun b _ => ?_
  split_ifs <;> simp [Dpoly_map]

private theorem testBit_mod_two_pow {j n b : ℕ} (hb : b < n) :
    (j % 2 ^ n).testBit b = j.testBit b := by
  rw [Nat.testBit_mod_two_pow]
  simp [hb]

private theorem testBit_top_of_lt {j n : ℕ} (hj : j < 2 ^ (n + 1)) :
    j.testBit n = decide (2 ^ n ≤ j) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpos : 0 < 2 ^ n := pow_pos (by decide) n
  have hlt : j / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hj; exact hj)
  by_cases hle : 2 ^ n ≤ j
  · have hdiv : j / 2 ^ n = 1 := le_antisymm (Nat.le_of_lt_succ hlt) (Nat.div_pos hle hpos)
    simp [hdiv, hle]
  · have hdiv : j / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv, hle]

theorem NpolyK_deg_and_ne {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    ∀ n j : ℕ, j < 2 ^ n → (NpolyK K n j).natDegree = j ∧ NpolyK K n j ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [NpolyK]
  | succ n ih =>
    intro j hj
    have hsplit : NpolyK K (n + 1) j =
        NpolyK K n (j % 2 ^ n) * (if j.testBit n then Dpoly K n else 1) := by
      unfold NpolyK
      rw [Finset.prod_range_succ]
      congr 1
      refine prod_congr rfl fun b hb => ?_
      rw [testBit_mod_two_pow (Finset.mem_range.mp hb)]
    have hpos : 0 < 2 ^ n := pow_pos (by decide) n
    have hmod_lt : j % 2 ^ n < 2 ^ n := Nat.mod_lt _ hpos
    obtain ⟨hd_low, hne_low⟩ := ih (j % 2 ^ n) hmod_lt
    rw [hsplit, testBit_top_of_lt hj]
    by_cases hle : 2 ^ n ≤ j
    · simp only [decide_eq_true hle, ↓reduceIte]
      have hne_d := Dpoly_ne_zero h2 n
      have hne := mul_ne_zero hne_low hne_d
      refine ⟨?_, hne⟩
      rw [natDegree_mul hne_low hne_d, hd_low, Dpoly_natDegree h2 n]
      have hlt : j / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hj; exact hj)
      have hdiv : j / 2 ^ n = 1 := le_antisymm (Nat.le_of_lt_succ hlt) (Nat.div_pos hle hpos)
      have hmd := Nat.mod_add_div j (2 ^ n)
      rw [hdiv, mul_one] at hmd
      omega
    · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, mul_one]
      have hmod : j % 2 ^ n = j := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hd_low hne_low ⊢
      exact ⟨hd_low, hne_low⟩

theorem NpolyK_natDegree {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {n j : ℕ} (hj : j < 2 ^ n) :
    (NpolyK K n j).natDegree = j := (NpolyK_deg_and_ne h2 n j hj).1

theorem NpolyK_ne_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {n j : ℕ} (hj : j < 2 ^ n) :
    NpolyK K n j ≠ 0 := (NpolyK_deg_and_ne h2 n j hj).2

/-- Degree-3 fibre lane polynomials `[1, X, 2X^2 - 1, X(2X^2 - 1)]`. -/
def lanePoly (K : Type) [Field K] (a : Lane) : K[X] := NpolyK K 2 a.val

theorem lanePoly_0 (K : Type) [Field K] : lanePoly K 0 = 1 := by
  simp [lanePoly, NpolyK]

theorem lanePoly_1 (K : Type) [Field K] : lanePoly K 1 = X := by
  have b0 : (1 : ℕ).testBit 0 = true := by decide
  have b1 : (1 : ℕ).testBit 1 = false := by decide
  simp [lanePoly, NpolyK, Finset.prod_range_succ, Dpoly, b0, b1]

theorem lanePoly_2 (K : Type) [Field K] : lanePoly K 2 = C 2 * X ^ 2 - 1 := by
  have b0 : (2 : ℕ).testBit 0 = false := by decide
  have b1 : (2 : ℕ).testBit 1 = true := by decide
  simp [lanePoly, NpolyK, Finset.prod_range_succ, Dpoly, dblPoly, b0, b1]

theorem lanePoly_3 (K : Type) [Field K] : lanePoly K 3 = X * (C 2 * X ^ 2 - 1) := by
  have b0 : (3 : ℕ).testBit 0 = true := by decide
  have b1 : (3 : ℕ).testBit 1 = true := by decide
  simp [lanePoly, NpolyK, Finset.prod_range_succ, Dpoly, dblPoly, b0, b1]

theorem NpolyK_8_eq (K : Type) [Field K] (t : Tail) (a : Lane) :
    NpolyK K 8 (4 * t.val + a.val) = lanePoly K a * (NpolyK K 6 t.val).comp (Dpoly K 2) := by
  unfold NpolyK lanePoly
  rw [show (8 : ℕ) = 2 + 6 by decide, Finset.prod_range_add]
  congr 1
  · refine prod_congr rfl fun b hb => ?_
    have hlt : b < 2 := Finset.mem_range.mp hb
    have hbit : (4 * t.val + a.val).testBit b = a.val.testBit b := by
      have ha : a.val < 2 ^ 2 := a.isLt
      have hmod : (4 * t.val + a.val) % 2 ^ 2 = a.val := by omega
      rw [← testBit_mod_two_pow hlt, hmod]
    rw [hbit]
  · rw [Polynomial.prod_comp]
    refine prod_congr rfl fun b _ => ?_
    have hbit : (4 * t.val + a.val).testBit (2 + b) = t.val.testBit b := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        pow_add, ← Nat.div_div_eq_div_mul]
      have ha : a.val < 4 := a.isLt
      have hdiv : (4 * t.val + a.val) / 2 ^ 2 = t.val := by omega
      rw [hdiv]
    rw [hbit]
    split_ifs
    · exact (Dpoly_comp 2 b).symm
    · simp

/-! ### Part 2: Generic degree-graded basis lemmas (`deg B_j = j`) -/

private theorem graded_deg {K : Type} [Field K] {N : ℕ} (B : Fin N → K[X])
    (hdeg : ∀ j : Fin N, (B j).natDegree = j.val) (c : Fin N → K) :
    (∑ j : Fin N, C (c j) * B j).natDegree ≤ N - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_le _ _).trans (by rw [hdeg j]; omega)

private theorem graded_inj {K : Type} [Field K] {N : ℕ} (B : Fin N → K[X])
    (hdeg : ∀ j : Fin N, (B j).natDegree = j.val) (hne : ∀ j : Fin N, B j ≠ 0) :
    Function.Injective (fun c : Fin N → K => ∑ j : Fin N, C (c j) * B j) := by
  intro c₁ c₂ heq
  have hsub : ∑ j : Fin N, C (c₁ j - c₂ j) * B j = 0 := by
    simp only [map_sub, sub_mul, sum_sub_distrib, heq, sub_self]
  suffices ∀ d : Fin N, c₁ d - c₂ d = 0 by
    ext d; exact sub_eq_zero.mp (this d)
  by_contra hnot
  push Not at hnot
  let S : Finset (Fin N) := univ.filter fun j => c₁ j - c₂ j ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨d, hd⟩ := hnot
    exact ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
  let m := S.max' hS
  have hm_mem : m ∈ S := max'_mem S hS
  have hm_ne : c₁ m - c₂ m ≠ 0 := (mem_filter.mp hm_mem).2
  have hcoeff : (∑ j : Fin N, C (c₁ j - c₂ j) * B j).coeff m.val =
      (c₁ m - c₂ m) * (B m).coeff m.val := by
    rw [finsetSum_coeff, Finset.sum_eq_single m]
    · rw [coeff_C_mul]
    · intro j _ hjm
      by_cases hj : c₁ j - c₂ j = 0
      · simp [hj]
      · have hle : j ≤ m := le_max' S j (mem_filter.mpr ⟨mem_univ _, hj⟩)
        have hlt : j.val < m.val := lt_of_le_of_ne hle (fun h => hjm (Fin.ext h))
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [hdeg j]; exact hlt), mul_zero]
    · intro h; exact (h (mem_univ _)).elim
  rw [hsub, coeff_zero] at hcoeff
  have hlc : (B m).coeff m.val ≠ 0 := by
    rw [← hdeg m]
    exact leadingCoeff_ne_zero.mpr (hne m)
  exact (mul_ne_zero hm_ne hlc) hcoeff.symm

private theorem graded_spans {K : Type} [Field K] {N : ℕ} (B : Fin N → K[X])
    (hdeg : ∀ j : Fin N, (B j).natDegree = j.val) (hne : ∀ j : Fin N, B j ≠ 0) :
    ∀ d : ℕ, d < N → ∀ P : K[X], P.natDegree ≤ d →
      ∃ c : Fin N → K, ∑ j : Fin N, C (c j) * B j = P := by
  intro d
  induction d with
  | zero =>
    intro hN P hP
    let j0 : Fin N := ⟨0, hN⟩
    have hB0 : B j0 = C ((B j0).coeff 0) := eq_C_of_natDegree_le_zero (by rw [hdeg j0])
    have hlc : (B j0).coeff 0 ≠ 0 := by
      intro h0
      apply hne j0
      rw [hB0, h0, map_zero]
    refine ⟨Pi.single j0 (P.coeff 0 / (B j0).coeff 0), ?_⟩
    rw [Finset.sum_eq_single j0]
    · rw [Pi.single_eq_same]
      calc C (P.coeff 0 / (B j0).coeff 0) * B j0
          = C (P.coeff 0 / (B j0).coeff 0) * C ((B j0).coeff 0) := by rw [← hB0]
        _ = C (P.coeff 0 / (B j0).coeff 0 * (B j0).coeff 0) := C_mul.symm
        _ = C (P.coeff 0) := by rw [div_mul_cancel₀ _ hlc]
        _ = P := (eq_C_of_natDegree_le_zero hP).symm
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
    · intro h; exact (h (mem_univ _)).elim
  | succ d ih =>
    intro hN P hP
    let jd : Fin N := ⟨d + 1, hN⟩
    have hlc : (B jd).coeff (d + 1) ≠ 0 := by
      have : (B jd).natDegree = d + 1 := hdeg jd
      rw [← this]
      exact leadingCoeff_ne_zero.mpr (hne jd)
    let α : K := P.coeff (d + 1) / (B jd).coeff (d + 1)
    let Q : K[X] := P - C α * B jd
    have hQdeg : Q.natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      simp only [Q, coeff_sub, coeff_C_mul]
      by_cases hmeq : m = d + 1
      · subst hmeq
        simp only [α, div_mul_cancel₀ _ hlc, sub_self]
      · have hgt : d + 1 < m := by omega
        rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m),
          coeff_eq_zero_of_natDegree_lt (by rw [hdeg jd]; exact hgt), mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih (by omega) Q hQdeg
    refine ⟨fun j => c j + if j = jd then α else 0, ?_⟩
    have hsum : (∑ j : Fin N, C (c j + if j = jd then α else 0) * B j) =
        (∑ j : Fin N, C (c j) * B j) + C α * B jd := by
      simp only [map_add, add_mul, sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single jd]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (mem_univ _)).elim
    rw [hsum, hc]
    simp [Q]

/-! ### Part 3: Concrete `lastBasis` and `lineBasis` -/

/-- V2 last-layer Chebyshev-product basis (`N_0, …, N_63`, degree `≤ 63`). -/
def lastBasis (K : Type) [Field K] : Basis Tail K :=
  ⟨{ toFun := fun c => ∑ t : Tail, C (c t) * NpolyK K 6 t.val
     map_add' := fun x y => by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
     map_smul' := fun r x => by
       simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc, ← mul_sum,
         smul_eq_C_mul] }⟩

/-- V2 first-fold line Chebyshev-product basis (`N_0, …, N_255`, degree `≤ 255`). -/
def lineBasis (K : Type) [Field K] : Basis Mid K :=
  ⟨{ toFun := fun c => ∑ m : Mid, C (c m) * NpolyK K 8 (4 * m.1.val + m.2.val)
     map_add' := fun x y => by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
     map_smul' := fun r x => by
       simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc, ← mul_sum,
         smul_eq_C_mul] }⟩

theorem lastBasis_apply (K : Type) [Field K] (c : Tail → K) :
    (lastBasis K).poly c = ∑ t : Tail, C (c t) * NpolyK K 6 t.val := by
  simp only [lastBasis, LinearMap.coe_mk, AddHom.coe_mk]

theorem lineBasis_apply (K : Type) [Field K] (c : Mid → K) :
    (lineBasis K).poly c = ∑ m : Mid, C (c m) * NpolyK K 8 (4 * m.1.val + m.2.val) := by
  simp only [lineBasis, LinearMap.coe_mk, AddHom.coe_mk]

attribute [local irreducible] NpolyK

private def midEquiv : Mid ≃ Fin 256 := finProdFinEquiv (m := 64) (n := 4)

private theorem midEquiv_val (m : Mid) : (midEquiv m).val = 4 * m.1.val + m.2.val := by
  change (finProdFinEquiv m).val = 4 * m.1.val + m.2.val
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  omega

theorem lastBasis_degree {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (c : Tail → K) :
    ((lastBasis K).poly c).natDegree ≤ 63 := by
  rw [lastBasis_apply]
  exact graded_deg (fun t : Tail => NpolyK K 6 t.val) (fun t => NpolyK_natDegree h2 t.isLt) c

theorem lastBasis_inj {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Injective (lastBasis K).poly := by
  intro c₁ c₂ h
  rw [lastBasis_apply, lastBasis_apply] at h
  exact graded_inj (fun t : Tail => NpolyK K 6 t.val)
    (fun t => NpolyK_natDegree h2 t.isLt) (fun t => NpolyK_ne_zero h2 t.isLt) h

theorem lastBasis_spans {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (P : K[X]) (hP : P.natDegree ≤ 63) :
    ∃ c, (lastBasis K).poly c = P := by
  obtain ⟨c, hc⟩ := graded_spans (fun t : Tail => NpolyK K 6 t.val)
    (fun t => NpolyK_natDegree h2 t.isLt) (fun t => NpolyK_ne_zero h2 t.isLt) 63 (by decide) P hP
  exact ⟨c, (lastBasis_apply K c).trans hc⟩

theorem lastBasis_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) (c : Tail → K₁) :
    ((lastBasis K₁).poly c).map f = (lastBasis K₂).poly (fun t => f (c t)) := by
  rw [lastBasis_apply, lastBasis_apply, Polynomial.map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Polynomial.map_mul, map_C, NpolyK_map]

theorem lineBasis_eq_fin256 (K : Type) [Field K] (c : Mid → K) :
    (lineBasis K).poly c = ∑ i : Fin 256, C (c (midEquiv.symm i)) * NpolyK K 8 i.val := by
  rw [lineBasis_apply, ← Equiv.sum_comp midEquiv]
  refine sum_congr rfl fun m _ => ?_
  rw [Equiv.symm_apply_apply, midEquiv_val]

theorem lineBasis_degree {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (c : Mid → K) :
    ((lineBasis K).poly c).natDegree ≤ 255 := by
  rw [lineBasis_eq_fin256]
  exact graded_deg (fun i : Fin 256 => NpolyK K 8 i.val) (fun i => NpolyK_natDegree h2 i.isLt) _

theorem lineBasis_inj {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Injective (lineBasis K).poly := by
  intro c₁ c₂ h
  rw [lineBasis_eq_fin256, lineBasis_eq_fin256] at h
  have h' := graded_inj (fun i : Fin 256 => NpolyK K 8 i.val)
    (fun i => NpolyK_natDegree h2 i.isLt) (fun i => NpolyK_ne_zero h2 i.isLt) h
  ext m
  have := congrFun h' (midEquiv m)
  simpa only [Equiv.symm_apply_apply] using this

theorem lineBasis_spans {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (P : K[X]) (hP : P.natDegree ≤ 255) :
    ∃ c, (lineBasis K).poly c = P := by
  obtain ⟨c', hc'⟩ := graded_spans (fun i : Fin 256 => NpolyK K 8 i.val)
    (fun i => NpolyK_natDegree h2 i.isLt) (fun i => NpolyK_ne_zero h2 i.isLt) 255 (by decide) P hP
  refine ⟨fun m => c' (midEquiv m), ?_⟩
  rw [lineBasis_eq_fin256]
  simpa only [Equiv.apply_symm_apply] using hc'

theorem lineBasis_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) (c : Mid → K₁) :
    ((lineBasis K₁).poly c).map f = (lineBasis K₂).poly (fun m => f (c m)) := by
  rw [lineBasis_apply, lineBasis_apply, Polynomial.map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Polynomial.map_mul, map_C, NpolyK_map]

theorem lineBasis_decomp (K : Type) [Field K] (c : Mid → K) :
    (lineBasis K).poly c =
      ∑ a : Lane, lanePoly K a * ((lastBasis K).poly (fun t => c (t, a))).comp (Dpoly K 2) := by
  rw [lineBasis_apply, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun a _ => ?_
  rw [lastBasis_apply, Polynomial.sum_comp, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [NpolyK_8_eq, Polynomial.mul_comp, C_comp]
  ring

/-! ### Part 4: Exact second-fold inverse `inv₁Equiv` (`line_sums_half_g`) -/

/-- Exact V2 line-fold inverse butterfly (`f5w24_one_tx.rs:289-341`, `projected_f5` line 91). -/
def inv₁Fun {K : Type} [Field K] (lx ly lz : K) (a : Lane → K) (j : Lane) : K :=
  if j.val = 0 then ((a 0 + a 1) + (a 2 + a 3)) / 4
  else if j.val = 1 then ((a 0 - a 1) / lx + (a 3 - a 2) / ly) / 4
  else if j.val = 2 then ((a 0 + a 1) - (a 2 + a 3)) / (4 * lz)
  else ((a 0 - a 1) / lx - (a 3 - a 2) / ly) / (4 * lz)

/-- Forward four-point line evaluation on `{lx, -lx, -ly, ly}` with `2*lx^2 - 1 = lz`, `2*ly^2 - 1 = -lz`. -/
def fwd₁Fun {K : Type} [Field K] (lx ly lz : K) (h : Lane → K) (j : Lane) : K :=
  if j.val = 0 then h 0 + lx * h 1 + lz * h 2 + lx * lz * h 3
  else if j.val = 1 then h 0 - lx * h 1 + lz * h 2 - lx * lz * h 3
  else if j.val = 2 then h 0 - ly * h 1 - lz * h 2 + ly * lz * h 3
  else h 0 + ly * h 1 - lz * h 2 - ly * lz * h 3

theorem inv₁_fwd₁ {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {lx ly lz : K}
    (hlx : lx ≠ 0) (hly : ly ≠ 0) (hlz : lz ≠ 0) (h : Lane → K) :
    inv₁Fun lx ly lz (fwd₁Fun lx ly lz h) = h := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  ext ⟨j, hj⟩
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [inv₁Fun, fwd₁Fun]; field_simp [h4, hlx, hly, hlz]; ring
  · simp [inv₁Fun, fwd₁Fun]; field_simp [h4, hlx, hly, hlz]; ring
  · simp [inv₁Fun, fwd₁Fun]; field_simp [h4, hlx, hly, hlz]; ring
  · simp [inv₁Fun, fwd₁Fun]; field_simp [h4, hlx, hly, hlz]; ring

theorem fwd₁_inv₁ {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {lx ly lz : K}
    (hlx : lx ≠ 0) (hly : ly ≠ 0) (hlz : lz ≠ 0) (a : Lane → K) :
    fwd₁Fun lx ly lz (inv₁Fun lx ly lz a) = a := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  ext ⟨j, hj⟩
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [inv₁Fun, fwd₁Fun]; field_simp [h4, hlx, hly, hlz]; ring
  · simp [inv₁Fun, fwd₁Fun]; field_simp [h4, hlx, hly, hlz]; ring
  · simp [inv₁Fun, fwd₁Fun]; field_simp [h4, hlx, hly, hlz]; ring
  · simp [inv₁Fun, fwd₁Fun]; field_simp [h4, hlx, hly, hlz]; ring

def inv₁Equiv {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {lx ly lz : K}
    (hlx : lx ≠ 0) (hly : ly ≠ 0) (hlz : lz ≠ 0) : (Lane → K) ≃ (Lane → K) where
  toFun := inv₁Fun lx ly lz
  invFun := fwd₁Fun lx ly lz
  left_inv := fwd₁_inv₁ h2 hlx hly hlz
  right_inv := inv₁_fwd₁ h2 hlx hly hlz

theorem lineBasis_localEval {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {lx ly lz zn : K} (hlx : lx ≠ 0) (hly : ly ≠ 0) (hlz : lz ≠ 0)
    (y : Lane → K) (hy0 : y 0 = lx) (hy1 : y 1 = -lx) (hy2 : y 2 = -ly) (hy3 : y 3 = ly)
    (hzx : 2 * lx ^ 2 - 1 = lz) (hzy : 2 * ly ^ 2 - 1 = -lz)
    (hphi : ∀ k : Lane, (Dpoly K 2).eval (y k) = zn)
    (c : Mid → K) (a : Lane) :
    inv₁Equiv h2 hlx hly hlz (fun k => ((lineBasis K).poly c).eval (y k)) a =
      ((lastBasis K).poly (fun t => c (t, a))).eval zn := by
  let h : Lane → K := fun b => ((lastBasis K).poly (fun t => c (t, b))).eval zn
  have heval : (fun k => ((lineBasis K).poly c).eval (y k)) = fwd₁Fun lx ly lz h := by
    ext ⟨k, hk⟩
    rw [lineBasis_decomp, eval_finsetSum, Fin.sum_univ_four]
    simp only [eval_mul, eval_comp, hphi, lanePoly_0, lanePoly_1, lanePoly_2, lanePoly_3,
      eval_one, eval_X, eval_sub, eval_pow, eval_C]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · change 1 * h 0 + y 0 * h 1 + (2 * y 0 ^ 2 - 1) * h 2 + y 0 * (2 * y 0 ^ 2 - 1) * h 3 = _
      rw [hy0, hzx]; simp [fwd₁Fun]
    · change 1 * h 0 + y 1 * h 1 + (2 * y 1 ^ 2 - 1) * h 2 + y 1 * (2 * y 1 ^ 2 - 1) * h 3 = _
      rw [hy1, neg_sq, hzx]; simp [fwd₁Fun]; ring
    · change 1 * h 0 + y 2 * h 1 + (2 * y 2 ^ 2 - 1) * h 2 + y 2 * (2 * y 2 ^ 2 - 1) * h 3 = _
      rw [hy2, neg_sq, hzy]; simp [fwd₁Fun]; ring
    · change 1 * h 0 + y 3 * h 1 + (2 * y 3 ^ 2 - 1) * h 2 + y 3 * (2 * y 3 ^ 2 - 1) * h 3 = _
      rw [hy3, hzy]; simp [fwd₁Fun]; ring
  rw [heval]
  exact congrFun (inv₁_fwd₁ h2 hlx hly hlz h) a


#print axioms lastBasis_spans
#print axioms lineBasis_spans
#print axioms lineBasis_localEval

end V2.Sound.Geom
