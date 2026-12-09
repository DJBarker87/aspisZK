import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # G35 Generic Lemmas for `traceGuard` (`68 + 2×22 = 112` block-upper-triangular + 3-zone degree) -/

set_option autoImplicit false

namespace AspisG35.TraceGeneric

open scoped BigOperators
open Matrix Finset

/-- `block_upper3_det_ne_zero`: `Fin n0 ⊕ Fin 2 × Fin m` block-upper-triangular matrix with
invertible top-left `n0×n0` block and invertible diagonal `m×m` blocks has nonzero determinant. -/
theorem block_upper3_det_ne_zero {K : Type*} [Field K] {n0 m : ℕ}
    (M : Matrix (Fin n0 ⊕ Fin 2 × Fin m) (Fin n0 ⊕ Fin 2 × Fin m) K)
    (hbl : ∀ (s : Fin 2) (q : Fin m) (j : Fin n0), M (Sum.inr (s, q)) (Sum.inl j) = 0)
    (hbo : ∀ (s t : Fin 2) (q j : Fin m), s ≠ t → M (Sum.inr (s, q)) (Sum.inr (t, j)) = 0)
    (h0 : (Matrix.of fun i j : Fin n0 => M (Sum.inl i) (Sum.inl j)).det ≠ 0)
    (h1 : ∀ s : Fin 2, (Matrix.of fun q j : Fin m => M (Sum.inr (s, q)) (Sum.inr (s, j))).det ≠ 0) :
    M.det ≠ 0 := by
  have hinj : ∀ v : Fin n0 ⊕ Fin 2 × Fin m → K, M.mulVec v = 0 → v = 0 := by
    intro v hv
    have hmul_zero : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K),
        A.det ≠ 0 → A.mulVec w = 0 → w = 0 := by
      intro n A w hd hw
      have h1' : (A⁻¹ * A).mulVec w = 0 := by rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
      rwa [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec] at h1'
    have hvr : ∀ s : Fin 2, (fun j : Fin m => v (Sum.inr (s, j))) = 0 := by
      intro s
      apply hmul_zero (Matrix.of fun q j : Fin m => M (Sum.inr (s, q)) (Sum.inr (s, j))) _ (h1 s)
      funext q
      have hrow := congrFun hv (Sum.inr (s, q))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hrow ⊢
      have hleft : ∑ j : Fin n0, M (Sum.inr (s, q)) (Sum.inl j) * v (Sum.inl j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hbl s q j, zero_mul]
      rw [hleft, zero_add, Fintype.sum_prod_type] at hrow
      rw [Finset.sum_eq_single s] at hrow
      · simpa [Matrix.of_apply] using hrow
      · intro t _ hts
        exact Finset.sum_eq_zero fun j _ => by rw [hbo s t q j hts.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ s) hm
    have hvl : (fun j : Fin n0 => v (Sum.inl j)) = 0 := by
      apply hmul_zero (Matrix.of fun i j : Fin n0 => M (Sum.inl i) (Sum.inl j)) _ h0
      funext i
      have hrow := congrFun hv (Sum.inl i)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hrow ⊢
      have hright : ∑ p : Fin 2 × Fin m, M (Sum.inl i) (Sum.inr p) * v (Sum.inr p) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        have h0p : v (Sum.inr p) = 0 := congrFun (hvr p.1) p.2
        rw [h0p, mul_zero]
      rw [hright, add_zero] at hrow
      simpa [Matrix.of_apply] using hrow
    funext x
    rcases x with j | ⟨s, j⟩
    · exact congrFun hvl j
    · exact congrFun (hvr s) j
  have hlin_inj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    exact hinj v hv
  have hbij : Function.Bijective M.mulVecLin :=
    (LinearMap.injective_iff_surjective.mp hlin_inj) |> fun hsur => ⟨hlin_inj, hsur⟩
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det M).mp (by
    let e := LinearEquiv.ofBijective M.mulVecLin hbij
    let N := LinearMap.toMatrix' e.symm.toLinearMap
    refine ⟨⟨M, N, ?_, ?_⟩, rfl⟩
    · apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply,
        N, Matrix.toLin'_toMatrix']
      change M.mulVecLin (e.symm v) = v
      exact e.apply_symm_apply v
    · apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply,
        N, Matrix.toLin'_toMatrix']
      change e.symm (M.mulVecLin v) = v
      exact e.symm_apply_apply v)
  intro hd
  rw [hd] at hu
  exact not_isUnit_zero ⟨u, hu⟩

/-- 3-zone determinant `totalDegree` bound for `68×68` `B23`:
- rows `0..23`: degree `0`
- rows `24..45`: `0` on columns `23..67`, degree `≤ colDeg2 ⟨j, _⟩` on columns `0..22`
- rows `46..67`: degree `≤ 255` everywhere
Since rows `24..45` (`22` rows) must match `22` of the `23` columns `0..22`, their total degree is
at most `(∑ j : Fin 23, colDeg2 j) - minDeg`. -/
theorem det_totalDegree_le_b23 {R : Type*} [CommRing R] {σ : Type*}
    (M : Matrix (Fin 68) (Fin 68) (MvPolynomial σ R))
    (colDeg2 : Fin 23 → ℕ) (minDeg : ℕ)
    (hmin : ∀ j : Fin 23, minDeg ≤ colDeg2 j)
    (hrow0 : ∀ (i j : Fin 68), i.val < 24 → (M i j).totalDegree = 0)
    (hrow2_zero : ∀ (i j : Fin 68), 24 ≤ i.val → i.val < 46 → 23 ≤ j.val → M i j = 0)
    (hrow2_deg : ∀ (i j : Fin 68) (hj : j.val < 23), 24 ≤ i.val → i.val < 46 →
      (M i j).totalDegree ≤ colDeg2 ⟨j.val, hj⟩)
    (hrow3_deg : ∀ (i j : Fin 68), 46 ≤ i.val → (M i j).totalDegree ≤ 255) :
    M.det.totalDegree ≤ ((∑ j : Fin 23, colDeg2 j) - minDeg) + 22 * 255 := by
  rw [Matrix.det_apply]
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ R) (D : ℕ),
      (∀ x ∈ s, (f x).totalDegree ≤ D) → (∑ x ∈ s, f x).totalDegree ≤ D := by
    intro ι s f D hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hf a (Finset.mem_insert_self _ _))
          (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
  have hprod : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ι → ℕ),
      (∀ x ∈ s, (f x).totalDegree ≤ d x) → (∏ x ∈ s, f x).totalDegree ≤ ∑ x ∈ s, d x := by
    intro ι s f d hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (hf a (Finset.mem_insert_self _ _))
          (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
  refine hsum (ι := Equiv.Perm (Fin 68)) Finset.univ _ _ fun π _ => ?_
  have hsmul : ((Equiv.Perm.sign π : ℤ) • ∏ i : Fin 68, M (π i) i).totalDegree ≤
      (∏ i : Fin 68, M (π i) i).totalDegree := MvPolynomial.totalDegree_smul_le _ _
  refine hsmul.trans ?_
  have hreidx : (∏ i : Fin 68, M (π i) i) = ∏ i : Fin 68, M i (π.symm i) := by
    refine Fintype.prod_equiv π _ _ fun i => ?_
    simp
  rw [hreidx]
  by_cases hvalid : ∀ i : Fin 68, 24 ≤ i.val → i.val < 46 → (π.symm i).val < 23
  · let d : Fin 68 → ℕ := fun i =>
      if h1 : i.val < 24 then 0
      else if h2 : i.val < 46 then colDeg2 ⟨(π.symm i).val, hvalid i (by omega) h2⟩
      else 255
    refine (hprod (ι := Fin 68) Finset.univ _ d fun i _ => ?_).trans ?_
    · dsimp only [d]
      by_cases h1 : i.val < 24
      · rw [dite_eq_left h1, hrow0 i _ h1]
      · rw [dite_eq_right h1]
        by_cases h2 : i.val < 46
        · rw [dite_eq_left h2]; exact hrow2_deg i (π.symm i) _ (by omega) h2
        · rw [dite_eq_right h2]; exact hrow3_deg i (π.symm i) (by omega)
    · let R2 : Finset (Fin 68) := Finset.univ.filter fun i => 24 ≤ i.val ∧ i.val < 46
      let R3 : Finset (Fin 68) := Finset.univ.filter fun i => 46 ≤ i.val
      have hsplit : ∑ i : Fin 68, d i = (∑ i ∈ R2, d i) + ∑ i ∈ R3, d i := by
        have hdisj : Disjoint R2 R3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        rw [← Finset.sum_union hdisj]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp only [Finset.mem_union, R2, R3, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
        dsimp only [d]
        rw [dite_eq_left (by omega)]
      rw [hsplit]
      apply Nat.add_le_add
      · -- Map `R2` injectively into `Fin 23` via `π.symm`
        let f : Fin 68 → Fin 23 := fun i =>
          if h : 24 ≤ i.val ∧ i.val < 46 then ⟨(π.symm i).val, hvalid i h.1 h.2⟩ else 0
        let S : Finset (Fin 23) := R2.image f
        have hfinj : Set.InjOn f R2 := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, R2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          simp only [f] at hab
          rw [dite_eq_left ha, dite_eq_left hb] at hab
          have hval := congrArg Fin.val hab
          exact π.symm.injective (Fin.ext hval)
        have hsumS : ∑ i ∈ R2, d i = ∑ j ∈ S, colDeg2 j := by
          rw [Finset.sum_image hfinj]
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [R2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [d, f, dite_eq_right (show ¬ i.val < 24 by omega), dite_eq_left hi.2, dite_eq_left hi]
        rw [hsumS]
        have hR2card : R2.card = 22 := by decide
        have hScard : S.card = 22 := by rw [Finset.card_image_of_injOn hfinj, hR2card]
        have hcompl_card : (Finset.univ \ S).card = 1 := by
          have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
          rw [Finset.card_univ, Fintype.card_fin, hScard] at hs
          omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcompl_card
        have hx_not : x ∉ S := by
          have : x ∈ Finset.univ \ S := by rw [hx]; exact Finset.mem_singleton_self x
          exact (Finset.mem_sdiff.mp this).2
        have hunion : insert x S = Finset.univ := by
          ext y
          simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
          by_cases hy : y ∈ S
          · exact Or.inr hy
          · left
            have : y ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
            rw [hx, Finset.mem_singleton] at this
            exact this
        have htot : colDeg2 x + ∑ j ∈ S, colDeg2 j = ∑ j : Fin 23, colDeg2 j := by
          rw [← Finset.sum_insert hx_not, hunion]
        have hmx := hmin x
        omega
      · have hR3sum : ∑ i ∈ R3, d i = ∑ _i ∈ R3, 255 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [R3, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [d, dite_eq_right (show ¬ i.val < 24 by omega), dite_eq_right (show ¬ i.val < 46 by omega)]
        rw [hR3sum, Finset.sum_const, smul_eq_mul]
        have hR3card : R3.card = 22 := by decide
        rw [hR3card]
  · push_neg at hvalid
    obtain ⟨i0, hi1, hi2, hj⟩ := hvalid
    have hzero : (∏ i : Fin 68, M i (π.symm i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) (hrow2_zero i0 (π.symm i0) hi1 hi2 hj)
    rw [hzero, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

/-! ## Split `34 + 34 = 68` row-function inverse certificate (`dotModAux` + `allRangeAux`) -/

def dotModAuxG (P : ℕ) : ℕ → List ℕ → List ℕ → ℕ
  | acc, a :: as, b :: bs => dotModAuxG P ((acc + a * b) % P) as bs
  | acc, _, _ => acc

def allRangeAuxG : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, hi, p => if hi ≤ lo then true else if hi = lo + 1 then p lo else false
  | fuel + 1, lo, hi, p =>
    if hi ≤ lo then true
    else if hi = lo + 1 then p lo
    else
      let mid := (lo + hi) / 2
      allRangeAuxG fuel lo mid p && allRangeAuxG fuel mid hi p

theorem allRangeAuxG_mem : ∀ (fuel lo hi : ℕ) (p : ℕ → Bool),
    hi - lo ≤ 2 ^ fuel →
    allRangeAuxG fuel lo hi p = true →
    ∀ k : ℕ, lo ≤ k → k < hi → p k = true
  | 0, lo, hi, p, hspan, hall, k, hlo, hhi => by
    unfold allRangeAuxG at hall
    have hnotle : ¬ hi ≤ lo := by omega
    have h1 : hi = lo + 1 := by
      have : hi - lo ≤ 1 := by simpa using hspan
      omega
    rw [ite_eq_right hnotle, ite_eq_left h1] at hall
    have hk : k = lo := by omega
    rwa [hk]
  | fuel + 1, lo, hi, p, hspan, hall, k, hlo, hhi => by
    unfold allRangeAuxG at hall
    have hnotle : ¬ hi ≤ lo := by omega
    rw [ite_eq_right hnotle] at hall
    by_cases h1 : hi = lo + 1
    · rw [ite_eq_left h1] at hall
      have hk : k = lo := by omega
      rwa [hk]
    · rw [ite_eq_right h1] at hall
      simp only [Bool.and_eq_true] at hall
      set mid := (lo + hi) / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hleft : mid - lo ≤ 2 ^ fuel := by omega
      have hright : hi - mid ≤ 2 ^ fuel := by omega
      by_cases hkm : k < mid
      · exact allRangeAuxG_mem fuel lo mid p hleft hall.1 k hlo hkm
      · exact allRangeAuxG_mem fuel mid hi p hright hall.2 k (by omega) hhi

private theorem dotModAuxG_mod (P : ℕ) : ∀ (as bs : List ℕ) (acc : ℕ),
    as.length = bs.length →
    dotModAuxG P acc as bs % P =
      (acc + ∑ k : Fin as.length, as.getD k.val 0 * bs.getD k.val 0) % P
  | [], [], acc, _ => by simp [dotModAuxG]
  | a :: as, b :: bs, acc, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [dotModAuxG]
    rw [dotModAuxG_mod P as bs ((acc + a * b) % P) hlen]
    rw [Nat.mod_add_mod, Nat.add_assoc]
    congr 1; congr 1
    symm
    change ∑ k : Fin (as.length + 1), (a :: as).getD k.val 0 * (b :: bs).getD k.val 0 = _
    rw [Fin.sum_univ_succ]
    rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem det_ne_zero_of_split_inv {P m : ℕ} [Fact (Nat.Prime P)]
    (rowAL rowAR rowBTL rowBTR : ℕ → List ℕ)
    (hAL : ∀ i : Fin (m + m), (rowAL i.val).length = m)
    (hAR : ∀ i : Fin (m + m), (rowAR i.val).length = m)
    (hBTL : ∀ j : Fin (m + m), (rowBTL j.val).length = m)
    (hBTR : ∀ j : Fin (m + m), (rowBTR j.val).length = m)
    (hok : ∀ i j : Fin (m + m),
      (dotModAuxG P 0 (rowAL i.val) (rowBTL j.val) +
        dotModAuxG P 0 (rowAR i.val) (rowBTR j.val)) % P = if i.val = j.val then 1 else 0) :
    (Matrix.of fun i j : Fin (m + m) =>
      ((if j.val < m then (rowAL i.val).getD j.val 0
        else (rowAR i.val).getD (j.val - m) 0 : ℕ) : ZMod P)).det ≠ 0 := by
  have hPgt : 1 < P := (Fact.out : Nat.Prime P).one_lt
  set MA : Matrix (Fin (m + m)) (Fin (m + m)) (ZMod P) :=
    Matrix.of fun i j =>
      ((if j.val < m then (rowAL i.val).getD j.val 0
        else (rowAR i.val).getD (j.val - m) 0 : ℕ) : ZMod P)
  set MB : Matrix (Fin (m + m)) (Fin (m + m)) (ZMod P) :=
    Matrix.of fun k j =>
      ((if k.val < m then (rowBTL j.val).getD k.val 0
        else (rowBTR j.val).getD (k.val - m) 0 : ℕ) : ZMod P)
  have hmul : MA * MB = 1 := by
    ext i j
    simp only [MA, MB, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fin.sum_univ_add]
    have hL : ∑ k : Fin m,
        ((if (Fin.castAdd m k).val < m then (rowAL i.val).getD (Fin.castAdd m k).val 0
          else (rowAR i.val).getD ((Fin.castAdd m k).val - m) 0 : ℕ) : ZMod P) *
        ((if (Fin.castAdd m k).val < m then (rowBTL j.val).getD (Fin.castAdd m k).val 0
          else (rowBTR j.val).getD ((Fin.castAdd m k).val - m) 0 : ℕ) : ZMod P) =
        ((∑ k : Fin m, (rowAL i.val).getD k.val 0 * (rowBTL j.val).getD k.val 0 : ℕ) : ZMod P) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Fin.val_castAdd, k.isLt, Nat.cast_mul]
    have hR : ∑ k : Fin m,
        ((if (Fin.natAdd m k).val < m then (rowAL i.val).getD (Fin.natAdd m k).val 0
          else (rowAR i.val).getD ((Fin.natAdd m k).val - m) 0 : ℕ) : ZMod P) *
        ((if (Fin.natAdd m k).val < m then (rowBTL j.val).getD (Fin.natAdd m k).val 0
          else (rowBTR j.val).getD ((Fin.natAdd m k).val - m) 0 : ℕ) : ZMod P) =
        ((∑ k : Fin m, (rowAR i.val).getD k.val 0 * (rowBTR j.val).getD k.val 0 : ℕ) : ZMod P) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Fin.val_natAdd, Nat.cast_mul]
    rw [hL, hR, ← Nat.cast_add, ← ZMod.natCast_mod]
    have hdL := dotModAuxG_mod P (rowAL i.val) (rowBTL j.val) 0 (by rw [hAL i, hBTL j])
    have hdR := dotModAuxG_mod P (rowAR i.val) (rowBTR j.val) 0 (by rw [hAR i, hBTR j])
    rw [zero_add] at hdL hdR
    have hsumL : (∑ k : Fin (rowAL i.val).length, (rowAL i.val).getD k.val 0 * (rowBTL j.val).getD k.val 0) =
        ∑ k : Fin m, (rowAL i.val).getD k.val 0 * (rowBTL j.val).getD k.val 0 :=
      Fintype.sum_equiv (finCongr (hAL i)) _ _ fun k => by simp
    have hsumR : (∑ k : Fin (rowAR i.val).length, (rowAR i.val).getD k.val 0 * (rowBTR j.val).getD k.val 0) =
        ∑ k : Fin m, (rowAR i.val).getD k.val 0 * (rowBTR j.val).getD k.val 0 :=
      Fintype.sum_equiv (finCongr (hAR i)) _ _ fun k => by simp
    rw [hsumL] at hdL; rw [hsumR] at hdR
    have hmod_eq :
        ((∑ k : Fin m, (rowAL i.val).getD k.val 0 * (rowBTL j.val).getD k.val 0) +
         (∑ k : Fin m, (rowAR i.val).getD k.val 0 * (rowBTR j.val).getD k.val 0)) % P =
        (dotModAuxG P 0 (rowAL i.val) (rowBTL j.val) +
         dotModAuxG P 0 (rowAR i.val) (rowBTR j.val)) % P := by
      rw [Nat.add_mod, ← hdL, ← hdR, ← Nat.add_mod]
    rw [hmod_eq, hok i j]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  intro hd
  have h1 : (MA * MB).det = 1 := by rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul, hd, zero_mul] at h1
  exact zero_ne_one h1

end AspisG35.TraceGeneric
