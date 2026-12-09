import AspisRefusalG4bG35

/-!
# G36 Guard 5 (`G4d`) Generic Infrastructure: Vandermonde Power Divisibility,
# Row-Block Determinant Degree Bounds, and Two-Block Schwartz-Zippel on `S₁²² × M31⁵⁶`

Provides:
1. `sub_dvd_aeval_sub`, `X_sub_X_prime`, `X_sub_X_not_dvd_of_ne_pair`, `prime_pow_dvd_of_dvd_mul`:
   elementary primality of `X b - X a` in `MvPolynomial σ R` over any integral domain `R`.
2. `van_pow_dvd_det`: if a square matrix `M` over `MvPolynomial (Fin n) R` has `m` disjoint
   `n`-row blocks where each row `q` of block `t` is `p_{t,j}(X q)`, then
   `(vandermondePoly n R) ^ m ∣ M.det`.
3. `totalDegree_homogeneous_mul`, `vandermondePoly_isHomogeneous`, `coeffDeg_le_of_mapC_mul`:
   factoring out `(vandermondePoly n R) ^ m` drops `totalDegree` by `m * (n * (n - 1) / 2)`
   while preserving `coeffDeg` unchanged.
4. `det_totalDegree_rowBlocks_le`: exact threshold-based top-`K` column-degree bound across
   disjoint query-row blocks (gives `≤ 99526` for `G4d`'s `1824 × 1824` Schur-complement matrix,
   dropping to `≤ 93982` after factoring `Δ^24`).
5. `limbVec56Of`, `failFrac_of_queries_chal56`, `failFrac_queries_chal56_sz_le`, and
   `van_factor_failFrac_le`: two-block Schwartz-Zippel over `(Fin 22 ↪ Fin 262144) × (Fin 56 → M31)`
   with `|S₁| = 262144` (via `nativeLineNode_injective_fin262144`) and `|M31| = 2147483647`.
-/

set_option autoImplicit false

namespace AspisG36.G4dGeneric

open scoped BigOperators
open FieldInstance54
open PTOP.GuardModel PTOP.EndLink PTOP.EndLinkPivot PTOP.QuickObligations PTOP.Satisfier
open ManySpend.Quick
open AspisG33.Generic AspisG33.Pin3
open AspisG34.Generic AspisG34.RankGeneric AspisG34.Pin3 AspisG34.G4a
open AspisG35.QRingGeneric AspisG35.Raw112 AspisG35.G4b
open MvPolynomial

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-! ## 1. `(x - y) ∣ p.aeval x - p.aeval y` and primality of `X b - X a` -/

theorem sub_dvd_aeval_sub {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Polynomial R) (x y : S) :
    (x - y) ∣ (Polynomial.aeval x p - Polynomial.aeval y p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    have heq : (Polynomial.aeval x p + Polynomial.aeval x q) -
        (Polynomial.aeval y p + Polynomial.aeval y q) =
        (Polynomial.aeval x p - Polynomial.aeval y p) +
        (Polynomial.aeval x q - Polynomial.aeval y q) := by ring
    rw [heq]
    exact dvd_add hp hq
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow x y k) _

section PrimeDiff

variable {σ R : Type*} [DecidableEq σ] [CommRing R] [IsDomain R]

noncomputable def substVar (a b : σ) : MvPolynomial σ R →+* MvPolynomial σ R :=
  (aeval (R := R) (fun i => if i = b then (X a : MvPolynomial σ R) else X i)).toRingHom

theorem substVar_X (a b i : σ) :
    substVar (R := R) a b (X i) = if i = b then X a else X i := by
  unfold substVar; simp

theorem substVar_C (a b : σ) (r : R) :
    substVar (R := R) a b (C r) = C r := by
  unfold substVar; simp

theorem X_sub_X_dvd_iff_substVar_eq_zero {a b : σ} (hab : a ≠ b) (p : MvPolynomial σ R) :
    (X b - X a : MvPolynomial σ R) ∣ p ↔ substVar a b p = 0 := by
  let e : σ ≃ Option {i : σ // i ≠ b} :=
    { toFun := fun i => if h : i = b then none else some ⟨i, h⟩
      invFun := fun o => o.elim b Subtype.val
      left_inv := fun i => by by_cases h : i = b <;> simp [h]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some x => simp [x.2] }
  let φ : MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {i : σ // i ≠ b} R) :=
    (renameEquiv R e).trans (optionEquivLeft R {i : σ // i ≠ b})
  have hφ_Xb : φ (X b) = Polynomial.X := by
    simp [φ, e, optionEquivLeft_X_none]
  have hφ_Xa : φ (X a) = Polynomial.C (X ⟨a, hab⟩) := by
    simp [φ, e, hab, optionEquivLeft_X_some]
  have hφ_sub : φ (X b - X a) = Polynomial.X - Polynomial.C (X ⟨a, hab⟩) := by
    rw [map_sub, hφ_Xb, hφ_Xa]
  have hφ_eval : ∀ q : MvPolynomial σ R,
      MvPolynomial.rename Subtype.val ((φ q).eval (X ⟨a, hab⟩)) = substVar a b q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      simp [φ, substVar_C, Polynomial.eval_C]
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, Polynomial.eval_add, map_add, map_add, h₁, h₂]
    | mul_X p₁ i h₁ =>
      rw [map_mul, Polynomial.eval_mul, map_mul, map_mul, h₁]
      congr 1
      by_cases hi : i = b
      · subst hi
        rw [hφ_Xb, Polynomial.eval_X, substVar_X, ite_eq_left rfl]
        simp
      · have hφ_Xi : φ (X i) = Polynomial.C (X ⟨i, hi⟩) := by
          simp [φ, e, hi, optionEquivLeft_X_some]
        rw [hφ_Xi, Polynomial.eval_C, substVar_X, ite_eq_right hi]
        simp
  have hrename_inj : Function.Injective (MvPolynomial.rename (R := R) (Subtype.val : {i : σ // i ≠ b} → σ)) :=
    MvPolynomial.rename_injective Subtype.val Subtype.val_injective
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_sub, substVar_X, substVar_X, ite_eq_left rfl, ite_eq_right hab, sub_self, zero_mul]
  · intro hsub
    have heval0 : (φ p).eval (X ⟨a, hab⟩) = 0 := by
      apply hrename_inj
      rw [map_zero, hφ_eval, hsub]
    have hdvd_poly : (Polynomial.X - Polynomial.C (X ⟨a, hab⟩)) ∣ φ p :=
      Polynomial.dvd_iff_isRoot.mpr heval0
    rcases hdvd_poly with ⟨q, hq⟩
    refine ⟨φ.symm q, ?_⟩
    apply φ.injective
    rw [map_mul, hφ_sub, φ.apply_symm_apply, hq]

theorem X_sub_X_prime {a b : σ} (hab : a ≠ b) :
    Prime (X b - X a : MvPolynomial σ R) := by
  have hne0 : (X b - X a : MvPolynomial σ R) ≠ 0 := by
    intro h
    have h1 := congrArg (MvPolynomial.eval (fun i => if i = b then (1 : R) else 0)) h
    simp [hab] at h1
  have hnotunit : ¬ IsUnit (X b - X a : MvPolynomial σ R) := by
    intro hu
    rcases hu.exists_right_inv with ⟨q, hq⟩
    have h1 := congrArg (substVar a b) hq
    rw [map_mul, map_sub, substVar_X, substVar_X, ite_eq_left rfl, ite_eq_right hab, sub_self, zero_mul, map_one] at h1
    exact zero_ne_one h1
  refine ⟨hne0, hnotunit, ?_⟩
  intro p q hpq
  rw [X_sub_X_dvd_iff_substVar_eq_zero hab] at hpq
  rw [map_mul] at hpq
  rcases mul_eq_zero.mp hpq with h | h
  · left; exact (X_sub_X_dvd_iff_substVar_eq_zero hab p).mpr h
  · right; exact (X_sub_X_dvd_iff_substVar_eq_zero hab q).mpr h

theorem X_sub_X_not_dvd_of_ne_pair {a b c d : σ} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ({a, b} : Finset σ) ≠ {c, d}) :
    ¬ ((X b - X a : MvPolynomial σ R) ∣ (X d - X c : MvPolynomial σ R)) := by
  rw [X_sub_X_dvd_iff_substVar_eq_zero hab]
  rw [map_sub, substVar_X, substVar_X]
  intro h
  have hdiff : ∃ z : σ, z ≠ a ∧ z ≠ b ∧ (z = c ∨ z = d) := by
    by_contra hall
    push Not at hall
    have hsub : ({c, d} : Finset σ) ⊆ {a, b} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      by_contra hnab
      push Not at hnab
      have hnot := hall z hnab.1 hnab.2
      tauto
    have hcard : ({c, d} : Finset σ).card = ({a, b} : Finset σ).card := by
      rw [Finset.card_pair hcd, Finset.card_pair hab]
    exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
  rcases hdiff with ⟨z, hza, hzb, hzc | hzd⟩
  · subst hzc
    have h1 := congrArg (MvPolynomial.eval (fun i => if i = z then (1 : R) else 0)) h
    by_cases hdb : d = b
    · subst hdb
      simp [hzb, hza, hza.symm, hzb.symm, hab.symm] at h1
    · simp [hzb, hdb, hcd.symm] at h1
  · subst hzd
    have h1 := congrArg (MvPolynomial.eval (fun i => if i = z then (1 : R) else 0)) h
    by_cases hcb : c = b
    · subst hcb
      simp [hzb, hza, hza.symm, hzb.symm, hab.symm] at h1
    · simp [hzb, hcb, hcd] at h1

theorem prime_pow_dvd_of_dvd_mul {A : Type*} [CommRing A] [IsDomain A]
    {p q r : A} (hp : Prime p) (hnd : ¬ p ∣ q) :
    ∀ m : ℕ, p ^ m ∣ q * r → p ^ m ∣ r := by
  intro m
  induction m generalizing r with
  | zero => intro _; rw [pow_zero]; exact one_dvd r
  | succ m ih =>
    intro h
    have hp1 : p ∣ q * r := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero m)) h
    have hpr : p ∣ r := (hp.dvd_or_dvd hp1).resolve_left hnd
    rcases hpr with ⟨r', rfl⟩
    rw [pow_succ', mul_left_comm] at h
    have h' : p ^ m ∣ q * r' := (mul_dvd_mul_iff_left hp.ne_zero).mp h
    rw [pow_succ']
    exact mul_dvd_mul_left p (ih h')

end PrimeDiff

/-! ## 2. Matrix row-block Vandermonde power divisibility -/

section DetVandermonde

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem det_sub_rows_eq {N m : ℕ} {S : Type*} [CommRing S]
    (M : Matrix (Fin N) (Fin N) S)
    (rA rB : Fin m → Fin N)
    (hB_inj : Function.Injective rB)
    (hdisj : ∀ t₁ t₂ : Fin m, rA t₁ ≠ rB t₂) :
    (Matrix.of fun i j =>
      if h : ∃ t : Fin m, rB t = i then M i j - M (rA (Classical.choose h)) j
      else M i j).det = M.det := by
  suffices hgen : ∀ s : Finset (Fin m),
      (Matrix.of fun i j =>
        if h : ∃ t ∈ s, rB t = i then M i j - M (rA (Classical.choose h)) j
        else M i j).det = M.det by
    have hfin := hgen Finset.univ
    convert hfin using 2
    ext i j
    simp only [Matrix.of_apply]
    by_cases h : ∃ t : Fin m, rB t = i
    · have h' : ∃ t ∈ (Finset.univ : Finset (Fin m)), rB t = i := by
        rcases h with ⟨t, ht⟩; exact ⟨t, Finset.mem_univ t, ht⟩
      rw [dite_eq_left h, dite_eq_left h']
      have heq : Classical.choose h = Classical.choose h' :=
        hB_inj ((Classical.choose_spec h).trans (Classical.choose_spec h').2.symm)
      rw [heq]
    · have h' : ¬ ∃ t ∈ (Finset.univ : Finset (Fin m)), rB t = i := by
        rintro ⟨t, _, ht⟩; exact h ⟨t, ht⟩
      rw [dite_eq_right h, dite_eq_right h']
  intro s
  induction s using Finset.induction_on with
  | empty =>
    congr 1; ext i j; simp
  | @insert t₀ s ht₀ ih =>
    let Ms : Matrix (Fin N) (Fin N) S := Matrix.of fun i j =>
      if h : ∃ t ∈ s, rB t = i then M i j - M (rA (Classical.choose h)) j else M i j
    have hMs_rA : Ms (rA t₀) = M (rA t₀) := by
      ext j
      simp only [Ms, Matrix.of_apply]
      rw [dite_eq_right]
      rintro ⟨t, _, ht⟩
      exact hdisj t₀ t ht.symm
    have hMs_rB : Ms (rB t₀) = M (rB t₀) := by
      ext j
      simp only [Ms, Matrix.of_apply]
      rw [dite_eq_right]
      rintro ⟨t, hts, ht⟩
      exact ht₀ (hB_inj ht ▸ hts)
    have hupd : (Matrix.of fun i j =>
        if h : ∃ t ∈ insert t₀ s, rB t = i then M i j - M (rA (Classical.choose h)) j
        else M i j) = Ms.updateRow (rB t₀) (Ms (rB t₀) + (-1 : S) • Ms (rA t₀)) := by
      ext i j
      by_cases hi : i = rB t₀
      · subst hi
        have h : ∃ t ∈ insert t₀ s, rB t = rB t₀ := ⟨t₀, Finset.mem_insert_self t₀ s, rfl⟩
        simp only [Matrix.of_apply, dite_eq_left h, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, neg_one_mul, ← sub_eq_add_neg, hMs_rB, hMs_rA]
        have hch : Classical.choose h = t₀ := hB_inj (Classical.choose_spec h).2
        rw [hch]
      · simp only [Matrix.of_apply, Matrix.updateRow_ne hi, Ms]
        by_cases h : ∃ t ∈ s, rB t = i
        · have h' : ∃ t ∈ insert t₀ s, rB t = i := by
            rcases h with ⟨t, hts, ht⟩; exact ⟨t, Finset.mem_insert_of_mem hts, ht⟩
          rw [dite_eq_left h', dite_eq_left h]
          have hch : Classical.choose h' = Classical.choose h :=
            hB_inj ((Classical.choose_spec h').2.trans (Classical.choose_spec h).2.symm)
          rw [hch]
        · have h' : ¬ ∃ t ∈ insert t₀ s, rB t = i := by
            rintro ⟨t, ht, hti⟩
            rcases Finset.mem_insert.mp ht with rfl | hts
            · exact hi hti.symm
            · exact h ⟨t, hts, hti⟩
          rw [dite_eq_right h', dite_eq_right h]
    rw [hupd, Matrix.det_updateRow_add_smul_self Ms (hdisj t₀ t₀).symm, ih]

noncomputable def vandermondePoly (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  ∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (X b - X a)

theorem van_pow_dvd_det {N n m : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) R))
    (rowEmb : Fin m → Fin n → Fin N)
    (hEmb_inj : Function.Injective (fun p : Fin m × Fin n => rowEmb p.1 p.2))
    (hpoly : ∀ (t : Fin m) (j : Fin N), ∃ p : Polynomial R,
      ∀ q : Fin n, M (rowEmb t q) j = Polynomial.aeval (X q) p) :
    (vandermondePoly n R) ^ m ∣ M.det := by
  have hpair : ∀ a b : Fin n, a < b → (X b - X a : MvPolynomial (Fin n) R) ^ m ∣ M.det := by
    intro a b hab
    have hB_inj : Function.Injective (fun t => rowEmb t b) := fun t₁ t₂ h =>
      congrArg Prod.fst (@hEmb_inj (t₁, b) (t₂, b) h)
    have hdisj : ∀ t₁ t₂ : Fin m, rowEmb t₁ a ≠ rowEmb t₂ b := fun t₁ t₂ h =>
      (ne_of_lt hab) (congrArg Prod.snd (@hEmb_inj (t₁, a) (t₂, b) h))
    let M' : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) R) := Matrix.of fun i j =>
      if h : ∃ t : Fin m, rowEmb t b = i then M i j - M (rowEmb (Classical.choose h) a) j
      else M i j
    have hdet' : M'.det = M.det := det_sub_rows_eq M (fun t => rowEmb t a) (fun t => rowEmb t b) hB_inj hdisj
    have hdvd_row : ∀ (t : Fin m) (j : Fin N), (X b - X a : MvPolynomial (Fin n) R) ∣ M' (rowEmb t b) j := by
      intro t j
      have h : ∃ t' : Fin m, rowEmb t' b = rowEmb t b := ⟨t, rfl⟩
      simp only [M', Matrix.of_apply, dite_eq_left h]
      have hch : Classical.choose h = t := hB_inj (Classical.choose_spec h)
      rw [hch]
      rcases hpoly t j with ⟨p, hp⟩
      rw [hp b, hp a]
      exact sub_dvd_aeval_sub p (X b) (X a)
    let M'' : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) R) := Matrix.of fun i j =>
      if h : ∃ t : Fin m, rowEmb t b = i then
        Classical.choose (hdvd_row (Classical.choose h) j)
      else M' i j
    let d : Fin N → MvPolynomial (Fin n) R := fun i =>
      if ∃ t : Fin m, rowEmb t b = i then (X b - X a) else 1
    have hfac : M' = Matrix.diagonal d * M'' := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.diagonal_mul]
      by_cases h : ∃ t : Fin m, rowEmb t b = i
      · simp only [d, M'', ite_eq_left h, Matrix.of_apply, dite_eq_left h]
        have hspec := Classical.choose_spec (hdvd_row (Classical.choose h) j)
        have hrow : rowEmb (Classical.choose h) b = i := Classical.choose_spec h
        have hEq : M' i j = M' (rowEmb (Classical.choose h) b) j := congrArg (fun r => M' r j) hrow.symm
        rw [hEq]; exact hspec
      · simp only [d, M'', ite_eq_right h, one_mul, Matrix.of_apply, dite_eq_right h]
    rw [← hdet', hfac, Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ i : Fin N, d i) = (X b - X a) ^ m := by
      have hfilt : (∏ i : Fin N, d i) =
          ∏ i ∈ Finset.univ.image (fun t : Fin m => rowEmb t b), (X b - X a : MvPolynomial (Fin n) R) := by
        rw [← Finset.prod_subset (Finset.subset_univ _)]
        · refine Finset.prod_congr rfl fun i hi => ?_
          rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
          simp [d]
        · intro i _ hi
          have hnot : ¬ ∃ t : Fin m, rowEmb t b = i := by
            rintro ⟨t, rfl⟩; exact hi (Finset.mem_image_of_mem _ (Finset.mem_univ t))
          simp [d, hnot]
      rw [hfilt, Finset.prod_const, Finset.card_image_of_injective _ hB_inj, Finset.card_fin]
    rw [hprod]
    exact dvd_mul_right _ _
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  have hvan_eq : vandermondePoly n R = ∏ p ∈ pairs, (X p.2 - X p.1) := by
    unfold vandermondePoly
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun s _ => (s.1, s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_Ioi.mp (Finset.mem_sigma.mp hs).2
    · intro s₁ _ s₂ _ h
      cases s₁; cases s₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro p hp
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hp⟩, rfl⟩
    · intro s _; rfl
  rw [hvan_eq, ← Finset.prod_pow]
  suffices hsub : ∀ s : Finset (Fin n × Fin n), s ⊆ pairs →
      (∏ p ∈ s, (X p.2 - X p.1 : MvPolynomial (Fin n) R) ^ m) ∣ M.det by
    exact hsub pairs Finset.Subset.rfl
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p₀ s hp₀ ih =>
    rw [Finset.prod_insert hp₀]
    have hp₀_lt : p₀.1 < p₀.2 := (Finset.mem_filter.mp (hs (Finset.mem_insert_self p₀ s))).2
    have h1 : (X p₀.2 - X p₀.1 : MvPolynomial (Fin n) R) ^ m ∣ M.det := hpair p₀.1 p₀.2 hp₀_lt
    have h2 : (∏ p ∈ s, (X p.2 - X p.1 : MvPolynomial (Fin n) R) ^ m) ∣ M.det :=
      ih (Finset.Subset.trans (Finset.subset_insert p₀ s) hs)
    rcases h2 with ⟨r, hr⟩
    have hprime : Prime (X p₀.2 - X p₀.1 : MvPolynomial (Fin n) R) :=
      X_sub_X_prime (ne_of_lt hp₀_lt)
    have hnd : ¬ ((X p₀.2 - X p₀.1 : MvPolynomial (Fin n) R) ∣
        ∏ p ∈ s, (X p.2 - X p.1 : MvPolynomial (Fin n) R) ^ m) := by
      intro hd
      have hex : ∃ p ∈ s, (X p₀.2 - X p₀.1 : MvPolynomial (Fin n) R) ∣ (X p.2 - X p.1 : MvPolynomial (Fin n) R) ^ m := by
        clear ih hs h1 hr hp₀
        revert hd
        induction s using Finset.induction_on with
        | empty =>
          intro hd
          simp only [Finset.prod_empty] at hd
          exact absurd (isUnit_of_dvd_one hd) hprime.not_isUnit
        | @insert p₁ t hp₁ iht =>
          intro hd
          rw [Finset.prod_insert hp₁] at hd
          rcases hprime.dvd_or_dvd hd with h | h
          · exact ⟨p₁, Finset.mem_insert_self _ _, h⟩
          · rcases iht h with ⟨p, hpt, hdp⟩
            exact ⟨p, Finset.mem_insert_of_mem hpt, hdp⟩
      rcases hex with ⟨p, hps, hdp⟩
      have hdp1 : (X p₀.2 - X p₀.1 : MvPolynomial (Fin n) R) ∣ (X p.2 - X p.1) :=
        hprime.dvd_of_dvd_pow hdp
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (hs (Finset.mem_insert_of_mem hps))).2
      have hne_pair : ({p₀.1, p₀.2} : Finset (Fin n)) ≠ {p.1, p.2} := by
        intro heq
        have h1mem : p₀.1 ∈ ({p.1, p.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
        have h2mem : p₀.2 ∈ ({p.1, p.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
        have hpeq : p₀ = p := by
          rcases h1mem with h1a | h1b <;> rcases h2mem with h2a | h2b
          · omega
          · exact Prod.ext h1a h2b
          · omega
          · omega
        exact hp₀ (hpeq ▸ hps)
      exact X_sub_X_not_dvd_of_ne_pair (ne_of_lt hp₀_lt) (ne_of_lt hp_lt) hne_pair hdp1
    rw [hr] at h1
    rcases prime_pow_dvd_of_dvd_mul hprime hnd m h1 with ⟨q, rfl⟩
    exact ⟨q, by rw [hr]; ring⟩

theorem totalDegree_homogeneous_mul {σ : Type*}
    {H Q : MvPolynomial σ R} {d : ℕ}
    (hH_hom : H.IsHomogeneous d) (hH_ne : H ≠ 0) (hQ_ne : Q ≠ 0) :
    d + Q.totalDegree ≤ (H * Q).totalDegree := by
  have hQ_top_ne : Q.homogeneousComponent Q.totalDegree ≠ 0 := by
    intro h0
    have hsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ_ne
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image Q.support (fun m => m.sum fun _ e => e) hsupp
    have hdeg_s : Finsupp.degree s = Q.totalDegree := by
      apply le_antisymm
      · exact Finset.le_sup (f := fun m => m.sum fun _ e => e) hs
      · exact Finset.sup_le fun m hm => hmax m hm
    have hc : (Q.homogeneousComponent Q.totalDegree).coeff s = Q.coeff s := by
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg_s]
    rw [h0, MvPolynomial.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc.symm
  have hcomp : (H * Q).homogeneousComponent (d + Q.totalDegree) =
      H * Q.homogeneousComponent Q.totalDegree := by
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    by_cases hsd : Finsupp.degree s = d + Q.totalDegree
    · rw [ite_eq_left hsd]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hH0 : H.coeff x.1 = 0
      · simp [hH0]
      · have hx1 : Finsupp.degree x.1 = d := by rw [Finsupp.degree_eq_weight_one]; exact hH_hom hH0
        have hsum : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
        have hdeg_add : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree s := by
          rw [← hsum, map_add]
        have hx2 : Finsupp.degree x.2 = Q.totalDegree := by omega
        rw [ite_eq_left hx2]
    · rw [ite_eq_right hsd]
      symm
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hH0 : H.coeff x.1 = 0
      · simp [hH0]
      · by_cases hx2 : Finsupp.degree x.2 = Q.totalDegree
        · have hx1 : Finsupp.degree x.1 = d := by rw [Finsupp.degree_eq_weight_one]; exact hH_hom hH0
          have hsum : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
          have hdeg_add : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree s := by
            rw [← hsum, map_add]
          omega
        · simp [hx2]
  have hcomp_ne : (H * Q).homogeneousComponent (d + Q.totalDegree) ≠ 0 := by
    rw [hcomp]
    exact mul_ne_zero hH_ne hQ_top_ne
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hcomp_ne
  have hs_in : s ∈ (H * Q).support ∧ Finsupp.degree s = d + Q.totalDegree := by
    have hc := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_homogeneousComponent] at hc
    by_cases hsd : Finsupp.degree s = d + Q.totalDegree
    · rw [ite_eq_left hsd] at hc
      exact ⟨MvPolynomial.mem_support_iff.mpr hc, hsd⟩
    · rw [ite_eq_right hsd] at hc; exact absurd rfl hc
  rw [← hs_in.2]
  exact Finset.le_sup (f := fun m => m.sum fun _ e => e) hs_in.1

theorem vandermondePoly_isHomogeneous (n : ℕ) :
    (vandermondePoly n R).IsHomogeneous (n * (n - 1) / 2) := by
  have hvan_eq : vandermondePoly n R =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (X p.2 - X p.1) := by
    unfold vandermondePoly
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun s _ => (s.1, s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_Ioi.mp (Finset.mem_sigma.mp hs).2
    · intro s₁ _ s₂ _ h; cases s₁; cases s₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hp⟩, rfl⟩
    · intro s _; rfl
  rw [hvan_eq]
  have hhom : (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      (X p.2 - X p.1 : MvPolynomial (Fin n) R)).IsHomogeneous
      (∑ _p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), 1) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun p _ => ?_
    exact (MvPolynomial.isHomogeneous_X R p.2).sub (MvPolynomial.isHomogeneous_X R p.1)
  have hcard : (∑ _p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), 1) = n * (n - 1) / 2 := by
    clear hvan_eq hhom
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    induction n with
    | zero => simp
    | succ k ih =>
      have hsplit : (Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2)).card =
          (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card + k := by
        let s1 := (Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2)).filter
          (fun p => p.2.val < k)
        let s2 := (Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2)).filter
          (fun p => ¬ p.2.val < k)
        have hdisj : Disjoint s1 s2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : s1 ∪ s2 = Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2) :=
          Finset.filter_union_filter_not_eq _ _
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
        congr 1
        · refine Finset.card_bij (fun (p : Fin (k + 1) × Fin (k + 1)) (hp : p ∈ s1) =>
              ((⟨p.1.val, lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                  (Finset.mem_filter.mp hp).2⟩ : Fin k),
               (⟨p.2.val, (Finset.mem_filter.mp hp).2⟩ : Fin k))) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          · intro p₁ _ p₂ _ h
            simp only [Prod.mk.injEq, Fin.mk.injEq] at h
            exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            refine ⟨(q.1.castSucc, q.2.castSucc), ?_, by ext <;> rfl⟩
            simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hq, q.2.isLt⟩
        · refine Eq.trans ?_ (Finset.card_fin k)
          refine Finset.card_bij (fun (p : Fin (k + 1) × Fin (k + 1)) (hp : p ∈ s2) => (⟨p.1.val, by
              have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              have hk2 := p.2.isLt
              have hge := (Finset.mem_filter.mp hp).2
              omega⟩ : Fin k)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ h
            have hk1 := (Finset.mem_filter.mp hp₁).2
            have hk2 := (Finset.mem_filter.mp hp₂).2
            have h1lt := p₁.2.isLt; have h2lt := p₂.2.isLt
            have hv1 : p₁.1.val = p₂.1.val := Fin.mk.inj h
            exact Prod.ext (Fin.ext hv1) (Fin.ext (by omega))
          · intro q _
            refine ⟨(q.castSucc, Fin.last k), ?_, Fin.ext rfl⟩
            simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨Fin.castSucc_lt_last q, by simp⟩
      rw [hsplit, ih]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 : (m + m) * (m + m - 1) / 2 = m * (2 * m - 1) := by
          have : (m + m) * (m + m - 1) = 2 * (m * (2 * m - 1)) := by
            have h2m : m + m = 2 * m := by ring
            rw [h2m]; ring
          rw [this, Nat.mul_div_right _ (by omega)]
        have h2 : (m + m + 1) * (m + m) / 2 = (2 * m + 1) * m := by
          have : (m + m + 1) * (m + m) = 2 * ((2 * m + 1) * m) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        simp only [Nat.add_sub_cancel, h1, h2]
        cases m with
        | zero => simp
        | succ m =>
          have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [hsub]; ring
      · have h1 : (2 * m + 1) * (2 * m) / 2 = (2 * m + 1) * m := by
          have : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        have h2 : (2 * m + 1 + 1) * (2 * m + 1) / 2 = (m + 1) * (2 * m + 1) := by
          have : (2 * m + 1 + 1) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        simp only [Nat.add_sub_cancel, h1, h2]
        ring
  rwa [hcard] at hhom

theorem coeffDeg_le_of_mapC_mul {σ τ K : Type*} [CommRing K] [IsDomain K]
    (H0 : MvPolynomial σ K) (Q : MvPolynomial σ (MvPolynomial τ K))
    (hH_ne : H0 ≠ 0) :
    coeffDeg Q ≤ coeffDeg (MvPolynomial.map MvPolynomial.C H0 * Q) := by
  by_cases hQ : Q = 0
  · simp [hQ, coeffDeg]
  let proj (n : τ →₀ ℕ) (P : MvPolynomial σ (MvPolynomial τ K)) : MvPolynomial σ K :=
    ∑ m ∈ P.support, MvPolynomial.monomial m ((P.coeff m).coeff n)
  have hproj_coeff : ∀ (n : τ →₀ ℕ) (P : MvPolynomial σ (MvPolynomial τ K)) (m : σ →₀ ℕ),
      (proj n P).coeff m = (P.coeff m).coeff n := by
    intro n P m
    simp only [proj, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro h; exact absurd hm h
    · have h0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      rw [h0, MvPolynomial.coeff_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbm : b ≠ m := fun h => hm (h ▸ hb)
      simp [hbm]
  have hproj_mapC_mul : ∀ (n : τ →₀ ℕ),
      proj n (MvPolynomial.map MvPolynomial.C H0 * Q) = H0 * proj n Q := by
    intro n
    ext m
    rw [hproj_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, hproj_coeff]
  refine Finset.sup_le fun m hm => ?_
  by_cases hc0 : Q.coeff m = 0
  · exact absurd hc0 (MvPolynomial.mem_support_iff.mp hm)
  refine Finset.sup_le fun n hn => ?_
  have hproj_ne : proj n Q ≠ 0 := by
    intro h0
    have := congrArg (fun p : MvPolynomial σ K => p.coeff m) h0
    rw [hproj_coeff, MvPolynomial.coeff_zero] at this
    exact MvPolynomial.mem_support_iff.mp hn this
  have hmul_ne : proj n (MvPolynomial.map MvPolynomial.C H0 * Q) ≠ 0 := by
    rw [hproj_mapC_mul]
    exact mul_ne_zero hH_ne hproj_ne
  obtain ⟨m', hm'⟩ := MvPolynomial.support_nonempty.mpr hmul_ne
  have hm'_coeff_ne : ((MvPolynomial.map MvPolynomial.C H0 * Q).coeff m').coeff n ≠ 0 := by
    rw [← hproj_coeff]
    exact MvPolynomial.mem_support_iff.mp hm'
  have hm'_supp : m' ∈ (MvPolynomial.map MvPolynomial.C H0 * Q).support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0; rw [h0, MvPolynomial.coeff_zero] at hm'_coeff_ne; exact hm'_coeff_ne rfl
  have hn_supp : n ∈ ((MvPolynomial.map MvPolynomial.C H0 * Q).coeff m').support :=
    MvPolynomial.mem_support_iff.mpr hm'_coeff_ne
  exact (Finset.le_sup (f := fun k : τ →₀ ℕ => k.sum fun _ e => e) hn_supp).trans
    (Finset.le_sup (f := fun k => ((MvPolynomial.map MvPolynomial.C H0 * Q).coeff k).totalDegree) hm'_supp)

theorem sum_subset_le_threshold {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ)
    (T : ℕ) (hts : t ⊆ s) :
    ∑ x ∈ t, f x ≤ t.card * T + ∑ x ∈ s, (f x - T) := by
  calc ∑ x ∈ t, f x
      ≤ ∑ x ∈ t, (T + (f x - T)) := Finset.sum_le_sum fun x _ => by omega
    _ = t.card * T + ∑ x ∈ t, (f x - T) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ t.card * T + ∑ x ∈ s, (f x - T) := Nat.add_le_add_left (Finset.sum_le_sum_of_subset hts) _

theorem vandermondePoly_eval_ne_zero {n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (u : Fin n → K) (hu : Function.Injective u) :
    MvPolynomial.eval u (vandermondePoly n K) ≠ 0 := by
  unfold vandermondePoly
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
  rw [map_sub, eval_X, eval_X]
  exact sub_ne_zero.mpr fun h => ne_of_gt (Finset.mem_Ioi.mp hb) (hu h)

theorem vandermondePoly_mapC {n : ℕ} {τ K : Type*} [CommRing K] :
    MvPolynomial.map (MvPolynomial.C : K →+* MvPolynomial τ K) (vandermondePoly n K) =
      vandermondePoly n (MvPolynomial τ K) := by
  unfold vandermondePoly
  simp [map_prod, map_sub, MvPolynomial.map_X]

theorem det_totalDegree_rowBlocks_le {N n m : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) R))
    (rowEmb : Fin m → Fin n → Fin N)
    (hEmb_inj : Function.Injective (fun p : Fin m × Fin n => rowEmb p.1 p.2))
    (pool : Fin m → Finset (Fin N))
    (blockDeg : Fin m → Fin N → ℕ)
    (thresh : Fin m → ℕ)
    (hnonq : ∀ i j : Fin N, (¬ ∃ t q, rowEmb t q = i) → (M i j).totalDegree = 0)
    (hzero : ∀ (t : Fin m) (q : Fin n) (j : Fin N), j ∉ pool t → M (rowEmb t q) j = 0)
    (hdeg : ∀ (t : Fin m) (q : Fin n) (j : Fin N), (M (rowEmb t q) j).totalDegree ≤ blockDeg t j) :
    M.det.totalDegree ≤ ∑ t : Fin m, (n * thresh t + ∑ j ∈ pool t, (blockDeg t j - thresh t)) := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun σ _ => ?_
  by_cases hprod0 : (∏ i : Fin N, M (σ i) i) = 0
  · simp [hprod0]
  have hterm : (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).totalDegree ≤
      (∏ i : Fin N, M (σ i) i).totalDegree := by
    rw [Units.smul_def, zsmul_eq_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hz : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) R).totalDegree = 0 := by
      rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)]; exact MvPolynomial.totalDegree_C _
    omega
  refine hterm.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  have hreidx : (∑ i : Fin N, (M (σ i) i).totalDegree) =
      ∑ r : Fin N, (M r (σ.symm r)).totalDegree := by
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    simp
  rw [hreidx]
  let qRows : Finset (Fin N) := Finset.univ.image (fun p : Fin m × Fin n => rowEmb p.1 p.2)
  have hsplit : (∑ r : Fin N, (M r (σ.symm r)).totalDegree) =
      ∑ r ∈ qRows, (M r (σ.symm r)).totalDegree := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
    apply hnonq
    rintro ⟨t, q, rfl⟩
    exact hr (Finset.mem_image_of_mem _ (Finset.mem_univ (t, q)))
  rw [hsplit, Finset.sum_image (fun x _ y _ h => hEmb_inj h), Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun t _ => ?_
  have hmem : ∀ q : Fin n, σ.symm (rowEmb t q) ∈ pool t := by
    intro q
    by_contra hnot
    have hz : M (rowEmb t q) (σ.symm (rowEmb t q)) = 0 := hzero t q _ hnot
    have hfac0 : M (σ (σ.symm (rowEmb t q))) (σ.symm (rowEmb t q)) = 0 := by simpa using hz
    exact hprod0 (Finset.prod_eq_zero (Finset.mem_univ (σ.symm (rowEmb t q))) hfac0)
  have hinj_t : Function.Injective (fun q : Fin n => σ.symm (rowEmb t q)) := fun q₁ q₂ h =>
    congrArg Prod.snd (@hEmb_inj (t, q₁) (t, q₂) (σ.symm.injective h))
  let img_t : Finset (Fin N) := Finset.univ.image (fun q : Fin n => σ.symm (rowEmb t q))
  have himg_sub : img_t ⊆ pool t := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨q, _, rfl⟩
    exact hmem q
  have himg_card : img_t.card = n := by
    rw [Finset.card_image_of_injective _ hinj_t, Finset.card_fin]
  calc ∑ q : Fin n, (M (rowEmb t q) (σ.symm (rowEmb t q))).totalDegree
      ≤ ∑ q : Fin n, blockDeg t (σ.symm (rowEmb t q)) := Finset.sum_le_sum fun q _ => hdeg t q _
    _ = ∑ j ∈ img_t, blockDeg t j := (Finset.sum_image (fun x _ y _ h => hinj_t h)).symm
    _ ≤ img_t.card * thresh t + ∑ j ∈ pool t, (blockDeg t j - thresh t) :=
        sum_subset_le_threshold (pool t) img_t (blockDeg t) (thresh t) himg_sub
    _ = n * thresh t + ∑ j ∈ pool t, (blockDeg t j - thresh t) := by rw [himg_card]

end DetVandermonde

/-! ## 3. 56-Limb Challenge Projection (`alpha`, `t0`, `t1`, `gamma`) and Two-Block SZ on `S₁²² × M31⁵⁶` -/

private abbrev UnusedG4dCarrier := (QM31 × QM31) × (WideE × WideE) × WideE
private abbrev Chal14Carrier := Fin 14 → QM31

def chal14Of (x : AttemptChallenge) : Fin 14 → QM31 := fun k =>
  if h : k.val < 10 then x.alpha ⟨k.val, h⟩
  else match k.val with
  | 10 => x.t0
  | 11 => x.t1
  | 12 => x.gamma.re
  | _ => x.gamma.im

def chal14To56Equiv : _root_.Equiv (Fin 14 → QM31) (Fin 56 → M31) where
  toFun f i := limb (f ⟨i.val / 4, by omega⟩) ⟨i.val % 4, by omega⟩
  invFun g k :=
    ⟨⟨g ⟨4 * k.val, by omega⟩, g ⟨4 * k.val + 1, by omega⟩⟩,
     ⟨g ⟨4 * k.val + 2, by omega⟩, g ⟨4 * k.val + 3, by omega⟩⟩⟩
  left_inv f := by
    funext k
    have h0 : (⟨(4 * k.val) / 4, by omega⟩ : Fin 14) = k := Fin.ext (by dsimp; omega)
    have h1 : (⟨(4 * k.val + 1) / 4, by omega⟩ : Fin 14) = k := Fin.ext (by dsimp; omega)
    have h2 : (⟨(4 * k.val + 2) / 4, by omega⟩ : Fin 14) = k := Fin.ext (by dsimp; omega)
    have h3 : (⟨(4 * k.val + 3) / 4, by omega⟩ : Fin 14) = k := Fin.ext (by dsimp; omega)
    have m0 : (⟨(4 * k.val) % 4, by omega⟩ : Fin 4) = 0 := Fin.ext (by dsimp; omega)
    have m1 : (⟨(4 * k.val + 1) % 4, by omega⟩ : Fin 4) = 1 := Fin.ext (by dsimp; omega)
    have m2 : (⟨(4 * k.val + 2) % 4, by omega⟩ : Fin 4) = 2 := Fin.ext (by dsimp; omega)
    have m3 : (⟨(4 * k.val + 3) % 4, by omega⟩ : Fin 4) = 3 := Fin.ext (by dsimp; omega)
    dsimp only
    rw [h0, h1, h2, h3, m0, m1, m2, m3]
    exact limb_ofLimb (f k)
  right_inv g := by
    funext i
    dsimp only
    have hi := i.isLt
    have hm : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · have hfin : (⟨i.val % 4, by omega⟩ : Fin 4) = 0 := Fin.ext h
      rw [hfin]; simp only [limb, Matrix.cons_val_zero]; congr 1; exact Fin.ext (by dsimp; omega)
    · have hfin : (⟨i.val % 4, by omega⟩ : Fin 4) = 1 := Fin.ext h
      rw [hfin]; simp only [limb, Matrix.cons_val_one, Matrix.cons_val_zero]; congr 1; exact Fin.ext (by dsimp; omega)
    · have hfin : (⟨i.val % 4, by omega⟩ : Fin 4) = 2 := Fin.ext h
      rw [hfin]; simp only [limb, Matrix.cons_val]; congr 1; exact Fin.ext (by dsimp; omega)
    · have hfin : (⟨i.val % 4, by omega⟩ : Fin 4) = 3 := Fin.ext h
      rw [hfin]; simp only [limb, Matrix.cons_val]; congr 1; exact Fin.ext (by dsimp; omega)

def limbVec56Of (x : AttemptChallenge) : Fin 56 → M31 :=
  chal14To56Equiv (chal14Of x)

private def attemptEquivG4d :
    _root_.Equiv AttemptChallenge (UnusedG4dCarrier × (Fin 22 ↪ Fin (4 * 65536)) × (Fin 14 → QM31)) where
  toFun x := (((x.lam, x.chi), (x.kappa, x.alpha0), x.alpha1), x.queries, chal14Of x)
  invFun p :=
    { lam := p.1.1.1
      chi := p.1.1.2
      alpha := fun i => p.2.2 ⟨i.val, by omega⟩
      t0 := p.2.2 ⟨10, by omega⟩
      t1 := p.2.2 ⟨11, by omega⟩
      gamma := ⟨p.2.2 ⟨12, by omega⟩, p.2.2 ⟨13, by omega⟩⟩
      kappa := p.1.2.1.1
      alpha0 := p.1.2.1.2
      alpha1 := p.1.2.2
      queries := p.2.1 }
  left_inv x := by
    cases x with
    | mk lam chi alpha t0 t1 gamma kappa alpha0 alpha1 queries =>
      cases gamma
      dsimp only
      congr 1
      funext i
      simp [chal14Of, i.isLt]
  right_inv p := by
    rcases p with ⟨⟨⟨_, _⟩, ⟨_, _⟩, _⟩, _, f⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext k
    dsimp only [chal14Of]
    have hk := k.isLt
    by_cases h10 : k.val < 10
    · rw [dite_eq_left h10]
    · rw [dite_eq_right h10]
      interval_cases hkv : k.val <;> exact congrArg f (Fin.ext hkv.symm)

theorem failFrac_of_queries_chal56
    (P : (Fin 22 ↪ Fin (4 * 65536)) → (Fin 56 → M31) → Prop)
    [d₁ : DecidablePred (fun x : AttemptChallenge => P x.queries (limbVec56Of x))]
    [d₂ : DecidablePred (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 56 → M31) => P p.1 p.2)] :
    @failFrac AttemptChallenge _ (fun x => P x.queries (limbVec56Of x)) d₁ =
      @failFrac ((Fin 22 ↪ Fin (4 * 65536)) × (Fin 56 → M31)) _ (fun p => P p.1 p.2) d₂ := by
  let e1 := attemptEquivG4d.trans
    (Equiv.prodCongr (Equiv.refl UnusedG4dCarrier)
      (Equiv.prodCongr (Equiv.refl (Fin 22 ↪ Fin (4 * 65536))) chal14To56Equiv))
  have h1 := @failFrac_equiv AttemptChallenge _ _ _ e1
    (fun p : UnusedG4dCarrier × (Fin 22 ↪ Fin (4 * 65536)) × (Fin 56 → M31) => P p.2.1 p.2.2)
    (fun p => d₂ p.2)
  have h2 : @failFrac AttemptChallenge _ (fun x => P x.queries (limbVec56Of x)) d₁ =
      @failFrac AttemptChallenge _ (fun x => P (e1 x).2.1 (e1 x).2.2) (fun x => d₂ (e1 x).2) :=
    failFrac_dec_irrel _ _ _
  rw [h2, h1]
  have h3 := @failFrac_prod_snd UnusedG4dCarrier ((Fin 22 ↪ Fin (4 * 65536)) × (Fin 56 → M31)) _ _ _
    (fun p => P p.1 p.2) d₂
  exact (failFrac_dec_irrel _ _ _).trans h3

private theorem card_filter_dec_irrel' {α : Type*} [Fintype α] (s : Finset α) (P : α → Prop)
    (d₁ d₂ : DecidablePred P) :
    (@Finset.filter _ P d₁ s).card = (@Finset.filter _ P d₂ s).card := by
  congr 1; ext x; simp

private theorem failFrac_emb_prod_sz_le
    {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]
    (nodeFn : ι → K) (hnode_inj : Function.Injective nodeFn)
    (hι : Fintype.card ι = 262144) (hK : Fintype.card K = FieldInstance54.P)
    (P : MvPolynomial (Fin 22) (MvPolynomial (Fin 56) K)) (d1 d2 : ℕ)
    (hd1 : P.totalDegree ≤ d1) (hd2 : coeffDeg P ≤ d2) (hne : P ≠ 0) :
    @failFrac ((Fin 22 ↪ ι) × (Fin 56 → K)) _
      (fun p => evalTwo (fun i => nodeFn (p.1 i)) p.2 P = 0) (Classical.decPred _) ≤
      ((1001 : NNRat) / 1000) * ((d1 : NNRat) / 262144 + (d2 : NNRat) / (FieldInstance54.P : NNRat)) := by
  let S1 : Finset K := Finset.univ.image nodeFn
  let S2 : Finset K := Finset.univ
  have hS1 : S1.card = 262144 := by
    rw [Finset.card_image_of_injective _ hnode_inj, Finset.card_univ, hι]
  have hS2 : S2.card = FieldInstance54.P := by
    rw [Finset.card_univ, hK]
  have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by rw [hS2]; decide)
  have hSZ2 := schwartz_zippel_two_block (K := K) (n₁ := 22) (n₂ := 56)
    P d1 d2 hd1 hd2 hne S1 S2 hS1_ne hS2_ne
  rw [hS1, hS2] at hSZ2
  let Pbox := Fintype.piFinset (fun _ : Fin 22 => S1) ×ˢ Fintype.piFinset (fun _ : Fin 56 => S2)
  have hcard_emb : (Finset.univ.filter (fun p : (Fin 22 ↪ ι) × (Fin 56 → K) =>
      evalTwo (fun i => nodeFn (p.1 i)) p.2 P = 0)).card ≤
      (Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card := by
    let emb : (Fin 22 ↪ ι) × (Fin 56 → K) → (Fin 22 → K) × (Fin 56 → K) :=
      fun p => (fun i => nodeFn (p.1 i), p.2)
    have hemb_inj : Function.Injective emb := by
      intro p₁ p₂ h
      have h1 : (fun i => nodeFn (p₁.1 i)) = (fun i => nodeFn (p₂.1 i)) := (Prod.mk.inj h).1
      have h2 : p₁.2 = p₂.2 := (Prod.mk.inj h).2
      refine Prod.ext (Function.Embedding.ext fun i => hnode_inj (congrFun h1 i)) h2
    refine Finset.card_le_card_of_injOn emb ?_ (fun _ _ _ _ h => hemb_inj h)
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_coe, Pbox, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, S1, S2,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨fun i => ⟨p.1 i, rfl⟩, fun _ => trivial⟩, hp⟩
  have hPpos : (0 : NNRat) < (FieldInstance54.P : NNRat) := by unfold FieldInstance54.P; positivity
  set P56 : NNRat := (FieldInstance54.P : NNRat) ^ 56
  set N22 : NNRat := (262144 : NNRat) ^ 22
  set D22 : NNRat := ((Nat.descFactorial 262144 22 : ℕ) : NNRat)
  have hN22pos : (0 : NNRat) < N22 := pow_pos (by norm_num) 22
  have hP56pos : (0 : NNRat) < P56 := pow_pos hPpos 56
  set rate : NNRat := (d1 : NNRat) / 262144 + (d2 : NNRat) / (FieldInstance54.P : NNRat)
  have hbox_le : ((Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card : NNRat) ≤
      rate * (N22 * P56) := by
    rw [card_filter_dec_irrel' Pbox (fun xy => evalTwo xy.1 xy.2 P = 0) _ _]
    exact (div_le_iff₀ (mul_pos hN22pos hP56pos)).mp hSZ2
  unfold failFrac
  have hcard_tot : ((Fintype.card ((Fin 22 ↪ ι) × (Fin 56 → K)) : ℕ) : NNRat) =
      D22 * P56 := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, hι, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin, hK]
    push_cast; rfl
  have hdesc_pos : (0 : NNRat) < D22 :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by decide))
  rw [hcard_tot]
  have hnum_le : ((Finset.univ.filter (fun p : (Fin 22 ↪ ι) × (Fin 56 → K) =>
      evalTwo (fun i => nodeFn (p.1 i)) p.2 P = 0)).card : NNRat) ≤
      rate * (N22 * P56) :=
    (Nat.cast_le.mpr hcard_emb).trans hbox_le
  have hstep : ((Finset.univ.filter (fun p : (Fin 22 ↪ ι) × (Fin 56 → K) =>
      evalTwo (fun i => nodeFn (p.1 i)) p.2 P = 0)).card : NNRat) /
      (D22 * P56) ≤ (rate * (N22 * P56)) / (D22 * P56) :=
    div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hdesc_pos hP56pos))
  have hcancel : (rate * (N22 * P56)) / (D22 * P56) = (N22 / D22) * rate := by
    rw [← mul_assoc, mul_div_mul_right _ _ (ne_of_gt hP56pos), mul_div_assoc, mul_comm rate]
  rw [card_filter_dec_irrel' Finset.univ (fun p : (Fin 22 ↪ ι) × (Fin 56 → K) =>
        evalTwo (fun i => nodeFn (p.1 i)) p.2 P = 0) _ _]
  exact hstep.trans (hcancel ▸ mul_le_mul_of_nonneg_right emb_prod_ratio_262144_22 (by positivity))

theorem failFrac_queries_chal56_sz_le
    (P : MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31)) (d1 d2 : ℕ)
    (hd1 : P.totalDegree ≤ d1) (hd2 : coeffDeg P ≤ d2) (hne : P ≠ 0) :
    failFrac (fun x : AttemptChallenge =>
      evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec56Of x) P = 0) ≤
      ((1001 : NNRat) / 1000) * ((d1 : NNRat) / 262144 + (d2 : NNRat) / (FieldInstance54.P : NNRat)) := by
  have h56 := @failFrac_of_queries_chal56
    (fun q y => evalTwo (fun i => nativeLineNode (q i).val) y P = 0)
    (Classical.decPred _) (Classical.decPred _)
  rw [failFrac_dec_irrel _ _ (Classical.decPred _), h56]
  have hM31 : Fintype.card M31 = FieldInstance54.P := by
    simp [FieldInstance54.M31, ZMod.card, FieldInstance54.P]
  exact failFrac_emb_prod_sz_le (fun n : Fin (4 * 65536) => nativeLineNode n.val)
    nativeLineNode_injective_fin262144 (Fintype.card_fin _) hM31 P d1 d2 hd1 hd2 hne

/-- Factor out `(vandermondePoly 22 _) ^ m` from `P` before applying two-block SZ on `S₁²² × M31⁵⁶`.
Since `nativeLineNode ∘ x.queries` is injective on `Fin 22`, the Vandermonde factor never vanishes
on `AttemptChallenge`, so `totalDegree` drops by `m * 231` at zero cost to `coeffDeg`. -/
theorem van_factor_failFrac_le
    (P : MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31)) (m D1 D2 : ℕ)
    (hm_le : m * 231 ≤ D1)
    (hdvd : (vandermondePoly 22 (MvPolynomial (Fin 56) M31)) ^ m ∣ P)
    (hD1 : P.totalDegree ≤ D1)
    (hD2 : coeffDeg P ≤ D2)
    (hne : P ≠ 0) :
    failFrac (fun x : AttemptChallenge =>
      evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec56Of x) P = 0) ≤
      ((1001 : NNRat) / 1000) *
        (((D1 - m * 231 : ℕ) : NNRat) / 262144 + (D2 : NNRat) / (FieldInstance54.P : NNRat)) := by
  rcases hdvd with ⟨Q, hPQ⟩
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPQ; exact hne hPQ
  have hV_ne : (vandermondePoly 22 (MvPolynomial (Fin 56) M31)) ^ m ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hPQ; exact hne hPQ
  have hV0_ne : (vandermondePoly 22 M31) ^ m ≠ 0 := by
    intro h0
    have hmap : MvPolynomial.map (MvPolynomial.C : M31 →+* MvPolynomial (Fin 56) M31)
        ((vandermondePoly 22 M31) ^ m) = (vandermondePoly 22 (MvPolynomial (Fin 56) M31)) ^ m := by
      rw [map_pow, vandermondePoly_mapC]
    rw [h0, map_zero] at hmap
    exact hV_ne hmap.symm
  have hV_hom : ((vandermondePoly 22 (MvPolynomial (Fin 56) M31)) ^ m).IsHomogeneous (m * 231) := by
    have h1 := vandermondePoly_isHomogeneous (R := MvPolynomial (Fin 56) M31) 22
    have h231 : 22 * (22 - 1) / 2 = 231 := by decide
    rw [h231] at h1
    simpa [Nat.mul_comm] using h1.pow m
  have hQ_deg : Q.totalDegree ≤ D1 - m * 231 := by
    have hsum := totalDegree_homogeneous_mul hV_hom hV_ne hQ_ne
    rw [← hPQ] at hsum
    omega
  have hQ_cdeg : coeffDeg Q ≤ D2 := by
    have hmap : MvPolynomial.map (MvPolynomial.C : M31 →+* MvPolynomial (Fin 56) M31)
        ((vandermondePoly 22 M31) ^ m) * Q = P := by
      rw [map_pow, vandermondePoly_mapC, ← hPQ]
    have hle := coeffDeg_le_of_mapC_mul ((vandermondePoly 22 M31) ^ m) Q hV0_ne
    rw [hmap] at hle
    exact hle.trans hD2
  have hcongr : failFrac (fun x : AttemptChallenge =>
        evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec56Of x) P = 0) =
      failFrac (fun x : AttemptChallenge =>
        evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec56Of x) Q = 0) := by
    refine failFrac_congr _ _ fun x => ?_
    rw [hPQ, evalTwo_isRingHom]
    simp only [RingHom.comp_apply, map_mul, map_pow, ← vandermondePoly_mapC]
    have hmap_eval : MvPolynomial.map (MvPolynomial.eval (limbVec56Of x))
        (MvPolynomial.map (MvPolynomial.C : M31 →+* MvPolynomial (Fin 56) M31) (vandermondePoly 22 M31)) =
        vandermondePoly 22 M31 := by
      rw [MvPolynomial.map_map]
      have hcomp : (MvPolynomial.eval (limbVec56Of x)).comp MvPolynomial.C = RingHom.id M31 := by
        ext r; simp
      rw [hcomp, MvPolynomial.map_id]
    rw [hmap_eval]
    have hinj : Function.Injective (fun q : Fin 22 => nativeLineNode (x.queries q).val) := fun q₁ q₂ h =>
      x.queries.injective (nativeLineNode_injective_fin262144 h)
    have hne_val : MvPolynomial.eval (fun q : Fin 22 => nativeLineNode (x.queries q).val)
        (vandermondePoly 22 M31) ^ m ≠ 0 :=
      pow_ne_zero m (vandermondePoly_eval_ne_zero _ hinj)
    exact mul_eq_zero_iff_left hne_val
  rw [hcongr]
  exact failFrac_queries_chal56_sz_le Q (D1 - m * 231) D2 hQ_deg hQ_cdeg hQ_ne

end AspisG36.G4dGeneric
