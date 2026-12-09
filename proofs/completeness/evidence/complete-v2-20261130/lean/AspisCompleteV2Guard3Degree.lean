import AspisCompleteV2Guard3Chart
import AspisCompleteV2GuardEarly3

/-! W12: exact polynomial representation and row-wise degree accounting for `coverageColumn`
(`round_guard3` / `GuardModel.earlySearch`) in the 40 M31 limbs of `c.alpha`.

Key proved facts:
1. `totalDegree_det_le_rows` and `scheduledChart_fail_fraction_rows`: row-wise degree version of
   `scheduledChart_fail_fraction`, giving `(∑ m < n, ∑ i ≤ m, R i) / |S|`.
2. `sum_leading_eq_weighted` and `coverageRowDeg_weighted_sum`: exact closed-form evaluation
   `∑ m : Fin 1272, ∑ i : Fin (m.val + 1), coverageRowDeg ⟨i.val, _⟩ = 13770396`
   (`13770396 / P ≈ 0.006412`, 6.47× tighter than the uniform degree-110 bound `89059080 / P`).
3. `coverageEntryS`, `coverageEntryS_deg`, `coverageEntryS_rep`: every `(coord, j)` entry of
   `coverageColumn` is represented by a polynomial of total degree `≤ coverageRowDegNat coord.val`
   in the 40 M31 limbs of `c.alpha`.
4. `earlySearch_fail_fraction_of_witness`: conditional on a single witness `a₀` satisfying
   `scheduledChart (coverageColumn (recOf a₀))` and `inactive (recOf a₀) 0`, the failure fraction
   of `earlySearch (recOf (alphaOf w))` over any finite box `S^(10*4)` is at most `13770396 / |S|`.
   A concrete Lean certificate for `scheduledChart (coverageColumn (recOf a₀))` remains open. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AspisRefine.CompleteV2Guard
open MvPolynomial Matrix FieldInstance54 PTOP.GuardModel
attribute [local instance] Classical.propDecidable

/-! ### Row-wise determinant degree and scheduledChart bound -/

theorem totalDegree_det_le_rows {F : Type} [CommRing F] {σ : Type} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ F))
    (R : Fin n → ℕ) (h : ∀ i j, (M i j).totalDegree ≤ R i) :
    M.det.totalDegree ≤ ∑ i, R i := by
  rw [← Matrix.det_transpose]
  exact totalDegree_det_le_columns M.transpose R (fun i j => h j i)

theorem scheduledChart_fail_fraction_rows {F : Type} [Field F] [DecidableEq F] {k n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) F))
    (R : Fin n → ℕ) (hdeg : ∀ i j, (M i j).totalDegree ≤ R i)
    (x₀ : Fin k → F) (hwit : PTOP.EndLink.scheduledChart (fun j i => eval x₀ (M i j)))
    (S : Finset F) (T : Finset (Fin k → F)) (hTS : T ⊆ Fintype.piFinset (fun _ => S))
    (hT : ∀ x ∈ T, ¬ PTOP.EndLink.scheduledChart (fun j i => eval x (M i j))) :
    (T.card : NNRat) / (S.card ^ k : NNRat) ≤
      (∑ m : Fin n, ∑ i : Fin (m.val + 1), R ⟨i.val, by omega⟩ : NNRat) / (S.card : NNRat) := by
  classical
  have hdet0 := (scheduledChart_iff_det_leading_ne_zero _).mp hwit
  let subM : (m : Fin n) → Matrix (Fin (m.val + 1)) (Fin (m.val + 1)) (MvPolynomial (Fin k) F) :=
    fun m i j => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hsub_eval : ∀ (m : Fin n) (x : Fin k → F),
      (subM m).map (eval x) = leadingSubmatrix (fun j i => eval x (M i j)) (m.val + 1) (by omega) := by
    intro m x; ext i j; rfl
  have hsub_ne : ∀ m : Fin n, (subM m).det ≠ 0 := by
    intro m
    refine det_ne_zero_of_witness (subM m) x₀ ?_
    rw [hsub_eval m x₀]
    exact hdet0 (m.val + 1) (by omega)
  have hsub_deg : ∀ m : Fin n, (subM m).det.totalDegree ≤ ∑ i : Fin (m.val + 1), R ⟨i.val, by omega⟩ := by
    intro m
    exact totalDegree_det_le_rows (subM m) (fun i => R ⟨i.val, by omega⟩) (fun i j => hdeg _ _)
  let Zm : Fin n → Finset (Fin k → F) := fun m =>
    (Fintype.piFinset (fun _ => S)).filter (fun x => eval x (subM m).det = 0)
  have hT_sub : T ⊆ Finset.univ.biUnion Zm := by
    intro x hx
    have hnot := hT x hx
    rw [scheduledChart_iff_det_leading_ne_zero] at hnot
    push_neg at hnot
    obtain ⟨m, hm, hdet_m⟩ := hnot
    cases m with
    | zero =>
      exfalso
      have h1 : (leadingSubmatrix (fun j i => eval x (M i j)) 0 hm).det = 1 := Matrix.det_fin_zero
      exact one_ne_zero (h1.symm.trans hdet_m)
    | succ m' =>
      refine Finset.mem_biUnion.mpr ⟨⟨m', by omega⟩, Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨hTS hx, ?_⟩
      rw [det_eval, hsub_eval ⟨m', by omega⟩ x]
      exact hdet_m
  have hcard_le : T.card ≤ ∑ m : Fin n, (Zm m).card :=
    (Finset.card_le_card hT_sub).trans Finset.card_biUnion_le
  have hsz : ∀ m : Fin n, ((Zm m).card : NNRat) / (S.card ^ k : NNRat) ≤
      (∑ i : Fin (m.val + 1), R ⟨i.val, by omega⟩ : NNRat) / (S.card : NNRat) := by
    intro m
    have h1 := MvPolynomial.schwartz_zippel_totalDegree (hsub_ne m) S
    have h2 : ((Zm m).card : NNRat) / (S.card ^ k : NNRat) ≤
        (((subM m).det.totalDegree : ℕ) : NNRat) / (S.card : NNRat) := by
      simpa [Zm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1
    refine h2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast hsub_deg m
  calc (T.card : NNRat) / (S.card ^ k : NNRat)
      ≤ ((∑ m : Fin n, (Zm m).card : ℕ) : NNRat) / (S.card ^ k : NNRat) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
    _ = ∑ m : Fin n, ((Zm m).card : NNRat) / (S.card ^ k : NNRat) := by
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ m : Fin n, (∑ i : Fin (m.val + 1), R ⟨i.val, by omega⟩ : NNRat) / (S.card : NNRat) :=
        Finset.sum_le_sum fun m _ => hsz m
    _ = (∑ m : Fin n, ∑ i : Fin (m.val + 1), R ⟨i.val, by omega⟩ : NNRat) / (S.card : NNRat) := by
        rw [← Finset.sum_div]

/-! ### Exact closed-form leading-minor degree sum for `coverageColumn` -/

theorem sum_leading_eq_weighted {n : ℕ} (f : Fin n → ℕ) :
    ∑ m : Fin n, ∑ i : Fin (m.val + 1), f ⟨i.val, by omega⟩ =
      ∑ i : Fin n, (n - i.val) * f i := by
  have h1 : ∀ m : Fin n, ∑ i : Fin (m.val + 1), f ⟨i.val, by omega⟩ =
      ∑ i : Fin n, if i.val ≤ m.val then f i else 0 := by
    intro m
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro i _; have hi := i.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩
    · intro i _; rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun m : Fin n => i.val ≤ m.val)).card = n - i.val := by
    have hbij : Finset.univ.filter (fun m : Fin n => i.val ≤ m.val) =
        (Finset.Ico i.val n).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro h; exact ⟨m.val, ⟨h, m.isLt⟩, rfl⟩
      · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩; exact ha1
    rw [hbij, Finset.card_image_of_injective]
    · simp [Nat.card_Ico]
    · intro a b h; ext; simpa using congrArg Fin.val h
  exact hcard

def kindDeg (m : ℕ) : ℕ :=
  if m = 0 then 10 else if m = 1 then 110 else if m = 2 then 10 else 27

def coverageRowDegNat (coord : ℕ) : ℕ :=
  if coord < 4 then 0
  else if coord < 1084 then
    let cidx := coord / 4
    let r := (cidx - 1) / 27
    let k := (cidx - 1) % 27 + 1
    r + (27 - k)
  else
    kindDeg (((coord - 1084) / 4) % 4)

private theorem sum_range_four (g : ℕ → ℕ) :
    ∑ l ∈ Finset.range 4, g l = g 0 + g 1 + g 2 + g 3 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

private theorem sum_k_closed (r : ℕ) (hr : r < 10) :
    ∑ k ∈ Finset.range 27, (4 * (1268 - 108 * r - 4 * k) - 6) * (r + (26 - k)) =
      ((27 * (5066 - 432 * r) * (r + 26) + 16 * 6201) - (5066 - 432 * r + 16 * (r + 26)) * 351) := by
  have hterm : ∀ k ∈ Finset.range 27,
      (4 * (1268 - 108 * r - 4 * k) - 6) * (r + (26 - k)) +
        (5066 - 432 * r + 16 * (r + 26)) * k =
      (5066 - 432 * r) * (r + 26) + 16 * (k * k) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    zify [show 108 * r ≤ 1268 by omega,
          show 4 * k ≤ 1268 - 108 * r by omega,
          show 6 ≤ 4 * (1268 - 108 * r - 4 * k) by omega,
          show k ≤ 26 by omega,
          show 432 * r ≤ 5066 by omega]
    ring
  have hsum := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have hk1 : ∑ k ∈ Finset.range 27, k = 351 := by decide
  have hk2 : ∑ k ∈ Finset.range 27, 16 * (k * k) = 16 * 6201 := by decide
  rw [hk1, hk2] at hsum
  have hm : 27 * ((5066 - 432 * r) * (r + 26)) = 27 * (5066 - 432 * r) * (r + 26) := by ring
  omega

private theorem sum_range_ten_mid :
    ∑ r ∈ Finset.range 10,
      ((27 * (5066 - 432 * r) * (r + 26) + 16 * 6201) - (5066 - 432 * r + 16 * (r + 26)) * 351) =
    13068450 := by decide

private theorem sum_range_tail :
    ∑ q ∈ Finset.range 47, (746 - 16 * q) * kindDeg (q % 4) = 701946 := by
  have hsplit : Finset.range 47 = Finset.Ico 0 44 ∪ Finset.Ico 44 47 := by
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega), Nat.Ico_zero_eq_range]
  rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 44 47)]
  have hlast : ∑ q ∈ Finset.Ico 44 47, (746 - 16 * q) * kindDeg (q % 4) = 3380 := by decide
  have h44 : ∑ q ∈ Finset.Ico 0 44, (746 - 16 * q) * kindDeg (q % 4) = 698566 := by
    have hbi : Finset.Ico 0 44 =
        (Finset.range 11 ×ˢ Finset.range 4).image (fun x => 4 * x.1 + x.2) := by
      ext q
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor
      · intro ⟨_, hhi⟩; exact ⟨q / 4, q % 4, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨b, m, ⟨hb, hm⟩, rfl⟩; omega
    rw [hbi, Finset.sum_image]
    · rw [Finset.sum_product]
      have hblk : ∀ b < 11,
          ∑ m ∈ Finset.range 4, (746 - 16 * (4 * b + m)) * kindDeg ((4 * b + m) % 4) =
          113746 - 10048 * b := by
        intro b hb
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hm0 : (4 * b + 0) % 4 = 0 := by omega
        have hm1 : (4 * b + 1) % 4 = 1 := by omega
        have hm2 : (4 * b + 2) % 4 = 2 := by omega
        have hm3 : (4 * b + 3) % 4 = 3 := by omega
        rw [hm0, hm1, hm2, hm3]
        dsimp only [kindDeg]
        norm_num; omega
      rw [Finset.sum_congr rfl fun b hb => hblk b (Finset.mem_range.mp hb)]
      decide
    · rintro ⟨b1, m1⟩ h1 ⟨b2, m2⟩ h2 hab
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      dsimp only at hab
      have hbm : b1 = b2 ∧ m1 = m2 := by omega
      rcases hbm with ⟨rfl, rfl⟩; rfl
  omega

private theorem hinner_mid (r : ℕ) (hr : r < 10) (k : ℕ) (hk : k < 27) :
    ∑ l ∈ Finset.range 4, (1272 - (4 * (1 + 27 * r + k) + l)) * (r + (26 - k)) =
      (4 * (1268 - 108 * r - 4 * k) - 6) * (r + (26 - k)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      ← add_mul, ← add_mul, ← add_mul]
  congr 1; omega

private theorem hinner_tail (q : ℕ) (hq : q < 47) :
    ∑ l ∈ Finset.range 4, (188 - (4 * q + l)) * kindDeg (q % 4) =
      (746 - 16 * q) * kindDeg (q % 4) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      ← add_mul, ← add_mul, ← add_mul]
  congr 1; omega

private theorem sum_range_mul_eq (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (a * b), f i =
      ∑ q ∈ Finset.range a, ∑ r ∈ Finset.range b, f (q * b + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private theorem coverageRowDegNat_mid (r k l : ℕ) (hr : r < 10) (hk : k < 27) (hl : l < 4) :
    coverageRowDegNat (4 + ((r * 27 + k) * 4 + l)) = r + (26 - k) := by
  unfold coverageRowDegNat
  have h1 : ¬ (4 + ((r * 27 + k) * 4 + l) < 4) := by omega
  have h2 : 4 + ((r * 27 + k) * 4 + l) < 1084 := by omega
  simp only [h1, h2, ite_false, ite_true]
  have hd : (4 + ((r * 27 + k) * 4 + l)) / 4 = 1 + 27 * r + k := by omega
  have hq : (1 + 27 * r + k - 1) / 27 = r := by omega
  have hm : (1 + 27 * r + k - 1) % 27 = k := by omega
  rw [hd, hq, hm]; omega

private theorem coverageRowDeg_mid_eq :
    ∑ i ∈ Finset.Ico 4 1084, (1272 - i) * coverageRowDegNat i =
      ∑ r ∈ Finset.range 10, ∑ k ∈ Finset.range 27, ∑ l ∈ Finset.range 4,
        (1272 - (4 * (1 + 27 * r + k) + l)) * (r + (26 - k)) := by
  rw [Finset.sum_Ico_eq_sum_range]
  change ∑ i ∈ Finset.range ((10 * 27) * 4), (1272 - (4 + i)) * coverageRowDegNat (4 + i) = _
  rw [sum_range_mul_eq (10 * 27) 4, sum_range_mul_eq 10 27]
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun k hk =>
    Finset.sum_congr rfl fun l hl => ?_
  have hr' := Finset.mem_range.mp hr
  have hk' := Finset.mem_range.mp hk
  have hl' := Finset.mem_range.mp hl
  rw [coverageRowDegNat_mid r k l hr' hk' hl']
  congr 1; omega

private theorem coverageRowDeg_mid_sum :
    ∑ i ∈ Finset.Ico 4 1084, (1272 - i) * coverageRowDegNat i = 13068450 := by
  rw [coverageRowDeg_mid_eq]
  have h2 : ∑ r ∈ Finset.range 10, ∑ k ∈ Finset.range 27, ∑ l ∈ Finset.range 4,
      (1272 - (4 * (1 + 27 * r + k) + l)) * (r + (26 - k)) =
      ∑ r ∈ Finset.range 10,
        ((27 * (5066 - 432 * r) * (r + 26) + 16 * 6201) - (5066 - 432 * r + 16 * (r + 26)) * 351) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_congr rfl fun k hk =>
          hinner_mid r (Finset.mem_range.mp hr) k (Finset.mem_range.mp hk)]
    exact sum_k_closed r (Finset.mem_range.mp hr)
  rw [h2]
  exact sum_range_ten_mid

private theorem coverageRowDeg_tail_sum :
    ∑ i ∈ Finset.Ico 1084 1272, (1272 - i) * coverageRowDegNat i = 701946 := by
  rw [Finset.sum_Ico_eq_sum_range]
  change ∑ i ∈ Finset.range (47 * 4), (1272 - (1084 + i)) * coverageRowDegNat (1084 + i) = _
  rw [sum_range_mul_eq 47 4]
  have heq : ∑ q ∈ Finset.range 47, ∑ l ∈ Finset.range 4,
      (1272 - (1084 + (q * 4 + l))) * coverageRowDegNat (1084 + (q * 4 + l)) =
      ∑ q ∈ Finset.range 47, ∑ l ∈ Finset.range 4,
        (188 - (4 * q + l)) * kindDeg (q % 4) := by
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun l hl => ?_
    have hq' := Finset.mem_range.mp hq
    have hl' := Finset.mem_range.mp hl
    have h1 : 1272 - (1084 + (q * 4 + l)) = 188 - (4 * q + l) := by omega
    have h2 : coverageRowDegNat (1084 + (q * 4 + l)) = kindDeg (q % 4) := by
      unfold coverageRowDegNat
      have ha : ¬ (1084 + (q * 4 + l) < 4) := by omega
      have hb : ¬ (1084 + (q * 4 + l) < 1084) := by omega
      simp only [ha, hb, ite_false]
      have hd : (1084 + (q * 4 + l) - 1084) / 4 = q := by omega
      rw [hd]
    rw [h1, h2]
  rw [heq, Finset.sum_congr rfl fun q hq => hinner_tail q (Finset.mem_range.mp hq)]
  exact sum_range_tail

theorem coverageRowDeg_weighted_sum :
    ∑ i : Fin 1272, (1272 - i.val) * coverageRowDegNat i.val = 13770396 := by
  have hsplit : ∑ i : Fin 1272, (1272 - i.val) * coverageRowDegNat i.val =
      ∑ i ∈ Finset.range 1272, (1272 - i) * coverageRowDegNat i := by
    simpa using (Fin.sum_univ_eq_sum_range (fun i => (1272 - i) * coverageRowDegNat i) 1272)
  rw [hsplit]
  have h1 : ∑ i ∈ Finset.range 1272, (1272 - i) * coverageRowDegNat i =
      (∑ i ∈ Finset.Ico 0 4, (1272 - i) * coverageRowDegNat i) +
      (∑ i ∈ Finset.Ico 4 1084, (1272 - i) * coverageRowDegNat i) +
      (∑ i ∈ Finset.Ico 1084 1272, (1272 - i) * coverageRowDegNat i) := by
    rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1084) (by omega : 1084 ≤ 1272),
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 4) (by omega : 4 ≤ 1084)]
  rw [h1, coverageRowDeg_mid_sum, coverageRowDeg_tail_sum]
  have hz : ∑ i ∈ Finset.Ico 0 4, (1272 - i) * coverageRowDegNat i = 0 := by decide
  rw [hz]

theorem coverageRowDeg_leading_sum :
    ∑ m : Fin 1272, ∑ i : Fin (m.val + 1), coverageRowDegNat i.val = 13770396 := by
  simpa using (sum_leading_eq_weighted (fun i : Fin 1272 => coverageRowDegNat i.val)).trans
    coverageRowDeg_weighted_sum

/-! ### Symbolic polynomial representation of `coverageColumn` -/

private theorem list_getD_le_21 (k : ℕ) :
    ([1,3,5,7,9,11,15,17,19,21] : List ℕ).getD k 0 ≤ 21 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
  all_goals simp [List.getD]

theorem exponent_le_26 (lane : ℕ) : exponent lane ≤ 26 := by
  unfold exponent
  split_ifs
  · omega
  · exact (list_getD_le_21 _).trans (by omega)

theorem deg_prod_list : ∀ (xs : List (Fin 4 → PV)) (ds : List ℕ),
    xs.length = ds.length →
    (∀ k (h1 : k < xs.length) (h2 : k < ds.length), Deg (xs[k]'h1) (ds[k]'h2)) →
    Deg (qprodS xs) ds.sum
  | [], [], _, _ => by simpa [qprodS] using deg_const 1
  | x :: xs, d :: ds, hl, h => by
    simp only [qprodS, List.sum_cons]
    exact deg_mul (h 0 (by simp) (by simp))
      (deg_prod_list xs ds (by simpa using hl)
        (fun k h1 h2 => h (k + 1) (by simpa using h1) (by simpa using h2)))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem deg_zeroS : Deg qzeroS 0 := fun _ => by simp [qzeroS]

theorem rep_zeroS (w : V → M31) : Rep w qzeroS 0 := by
  unfold Rep; funext i; fin_cases i <;> simp [qzeroS, evS, limb]

theorem kindS_deg_tight (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
    (m : Fin 4) (row : Fin 10 → Bool) : Deg (kindS ord fst m row) (kindDeg m.val) := by
  rcases m with ⟨m, hm⟩
  interval_cases m
  · simpa [kindS, kindDeg] using kind1_deg row
  · simpa [kindS, kindDeg] using kindPt_deg succS 11 succ_deg row
  · simpa [kindS, kindDeg] using deg_mono (kindPt_deg absorbS 1 absorb_deg row) (by omega)
  · simpa [kindS, kindDeg] using kind4_deg (dcOf ord fst row)

def semanticLinearS (lane row round : ℕ) : Fin 4 → PV :=
  qsumS (List.ofFn fun j : Fin 10 =>
    if j.val < round then qmul (alphaS j) (qconstS (semanticWeight lane j.val))
    else if round < j.val ∧ bit row j.val then qconstS (semanticWeight lane j.val)
    else qzeroS)

theorem semanticLinearS_deg (lane row round : ℕ) : Deg (semanticLinearS lane row round) 1 := by
  apply deg_sum
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  split_ifs
  · exact deg_mono (deg_mul (deg_alpha j) (deg_const _)) (by omega)
  · exact deg_mono (deg_const _) (by omega)
  · exact deg_mono deg_zeroS (by omega)

def polyCoefficientS (lane row round k : ℕ) : Fin 4 → PV :=
  qaddS
    (if k ≤ exponent lane then
      qmul (qmul (qconstS (Nat.choose (exponent lane) k : QM31))
        (qpow (semanticLinearS lane row round) (exponent lane - k)))
        (qconstS (semanticWeight lane round ^ k))
    else qzeroS)
    (if lane = 27 ∧ k = 0 then qconstS 1 else qzeroS)

theorem polyCoefficientS_deg (lane row round k : ℕ) :
    Deg (polyCoefficientS lane row round k) (if k ≤ exponent lane then exponent lane - k else 0) := by
  unfold polyCoefficientS
  apply deg_add
  · split_ifs with h
    · have hp := qpow_deg (semanticLinearS lane row round) 1 (semanticLinearS_deg lane row round)
        (exponent lane - k)
      have hm1 := deg_mul (deg_const (Nat.choose (exponent lane) k : QM31)) hp
      have hm2 := deg_mul hm1 (deg_const (semanticWeight lane round ^ k))
      exact deg_mono hm2 (by omega)
    · exact deg_zeroS
  · split_ifs <;> exact deg_mono (by first | exact deg_const 1 | exact deg_zeroS) (Nat.zero_le _)

def semanticPrefixS (row round : ℕ) : Fin 4 → PV :=
  qprodS (List.ofFn fun j : Fin 10 =>
    if j.val < round then
      if bit row j.val then alphaS j else qsubS (qconstS 1) (alphaS j)
    else qconstS 1)

theorem semanticPrefixS_deg (row round : ℕ) : Deg (semanticPrefixS row round) round := by
  unfold semanticPrefixS
  let ds : List ℕ := List.ofFn fun j : Fin 10 => if j.val < round then 1 else 0
  have hdeg := deg_prod_list
    (List.ofFn fun j : Fin 10 =>
      if j.val < round then
        if bit row j.val then alphaS j else qsubS (qconstS 1) (alphaS j)
      else qconstS 1)
    ds (by simp [ds]) (by
      intro k h1 h2
      simp only [List.getElem_ofFn, ds]
      by_cases hk : k < round
      · simp only [hk, ite_true]
        by_cases hb : bit row k = true
        · simp only [hb, ite_true]; exact deg_alpha _
        · simp only [hb, ite_false]; exact deg_sub (deg_mono (deg_const 1) (by omega)) (deg_alpha _)
      · simp only [hk, ite_false]; exact deg_const 1)
  have hsum : ds.sum ≤ round := by
    rw [show ds.sum = ∑ j : Fin 10, (if j.val < round then 1 else 0) from List.sum_ofFn]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hsub : (Finset.univ.filter fun j : Fin 10 => j.val < round).image Fin.val ⊆
        Finset.range round := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hcard
    exact hcard
  exact deg_mono hdeg hsum

def semanticsS (lane row : ℕ) (coord : Fin 271) : Fin 4 → PV :=
  if lane = 28 then
    qconstS (∑ j : Fin 56, if tau j.val = row then
      let k := j.val % 28
      let i := 8 + j.val / 28
      if coord.val = 0 then (if k = 0 then 1024 else 512)
      else if 0 < k ∧ coord.val = 1 + 27 * i + k - 1 then (if i = 8 then 2 else 1) else 0
    else 0)
  else if coord.val = 0 then
    qconstS (((∑ j : Fin 10, if bit row j.val then semanticWeight lane j.val else 0) ^ exponent lane +
      if lane = 27 then 1 else 0) * semanticTower lane)
  else
    let round := (coord.val - 1) / 27
    let k := (coord.val - 1) % 27 + 1
    qmul (qmul (semanticPrefixS row round) (qconstS (semanticTower lane)))
      (qaddS
        (if bit row round then qzeroS else polyCoefficientS lane row round k)
        (if bit row round then polyCoefficientS lane row round (k - 1)
         else qsubS qzeroS (polyCoefficientS lane row round (k - 1))))

theorem semanticsS_deg (lane row : ℕ) (coord : Fin 271) :
    Deg (semanticsS lane row coord)
      (if coord.val = 0 then 0 else (coord.val - 1) / 27 + (27 - ((coord.val - 1) % 27 + 1))) := by
  unfold semanticsS
  by_cases hl : lane = 28
  · simp only [hl, ite_true]
    exact deg_mono (deg_const _) (Nat.zero_le _)
  · simp only [hl, ite_false]
    by_cases hc : coord.val = 0
    · simp only [hc, ite_true]
      exact deg_const _
    · simp only [hc, ite_false]
      set r := (coord.val - 1) / 27
      set k := (coord.val - 1) % 27 + 1
      have he := exponent_le_26 lane
      have hk_le : (if k ≤ exponent lane then exponent lane - k else 0) ≤ 27 - k := by
        split_ifs <;> omega
      have hkm_le : (if k - 1 ≤ exponent lane then exponent lane - (k - 1) else 0) ≤ 27 - k := by
        split_ifs <;> omega
      have h1 : Deg (if bit row r then qzeroS else polyCoefficientS lane row r k) (27 - k) := by
        split_ifs
        · exact deg_mono deg_zeroS (Nat.zero_le _)
        · exact deg_mono (polyCoefficientS_deg lane row r k) hk_le
      have h2 : Deg (if bit row r then polyCoefficientS lane row r (k - 1)
          else qsubS qzeroS (polyCoefficientS lane row r (k - 1))) (27 - k) := by
        split_ifs
        · exact deg_mono (polyCoefficientS_deg lane row r (k - 1)) hkm_le
        · exact deg_sub (deg_mono deg_zeroS (Nat.zero_le _))
            (deg_mono (polyCoefficientS_deg lane row r (k - 1)) hkm_le)
      have hleft := deg_mul (semanticPrefixS_deg row r) (deg_const (semanticTower lane))
      exact deg_mono (deg_mul hleft (deg_add h1 h2)) (by omega)

def balancedSemanticsS (inact : Fin 1024 → Prop) (lane : ℕ) (row : Fin 1024)
    (coord : Fin 271) : Fin 4 → PV :=
  if inact row then qsubS (semanticsS lane row.val coord) (semanticsS lane 0 coord)
  else semanticsS lane row.val coord

theorem balancedSemanticsS_deg (inact : Fin 1024 → Prop) (lane : ℕ) (row : Fin 1024)
    (coord : Fin 271) :
    Deg (balancedSemanticsS inact lane row coord)
      (if coord.val = 0 then 0 else (coord.val - 1) / 27 + (27 - ((coord.val - 1) % 27 + 1))) := by
  unfold balancedSemanticsS
  by_cases hi : inact row
  · simp only [hi, ite_true]
    exact deg_sub (semanticsS_deg lane row.val coord) (semanticsS_deg lane 0 coord)
  · simp only [hi, ite_false]
    exact semanticsS_deg lane row.val coord

/-- Symbolic polynomial for entry `(coord, j)` of `coverageColumn`. -/
def coverageEntryS (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
    (inact : Fin 1024 → Prop) (coord j : Fin 1272) : PV :=
  let (lane, row, beta) := coverageCell j
  if h : coord.val < 1084 then
    (qmul (balancedSemanticsS inact lane row ⟨coord.val / 4, by omega⟩) (qconstS (tower beta)))
      ⟨coord.val % 4, by omega⟩
  else
    let offset := 1084 + 16 * (if lane < 26 then lane - 16 else lane - 17)
    if offset ≤ coord.val ∧ coord.val < offset + (if lane = 28 then 12 else 16) then
      let m : Fin 4 := ⟨(coord.val - offset) / 4 % 4, by omega⟩
      let vS := qsubS (kindS ord fst m (physicalRow row))
        (if inact row then kindS ord fst m (physicalRow 0) else qzeroS)
      (qmul vS (qconstS (tower beta))) ⟨(coord.val - offset) % 4, by omega⟩
    else 0

theorem coverageEntryS_deg (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool))
    (fst : Fin 56 → Fin 1024) (inact : Fin 1024 → Prop) (coord j : Fin 1272) :
    (coverageEntryS ord fst inact coord j).totalDegree ≤ coverageRowDegNat coord.val := by
  unfold coverageEntryS coverageRowDegNat
  rcases hcell : coverageCell j with ⟨lane, row, beta⟩
  dsimp only
  by_cases hlt : coord.val < 1084
  · simp only [hlt, dite_true]
    have hmul := deg_mul (balancedSemanticsS_deg inact lane row ⟨coord.val / 4, by omega⟩)
      (deg_const (tower beta))
    have hd := hmul ⟨coord.val % 4, by omega⟩
    by_cases h4 : coord.val < 4
    · have h0 : coord.val / 4 = 0 := by omega
      simp only [h4, h0, ite_true, add_zero] at hd ⊢
      exact hd
    · have hnz : coord.val / 4 ≠ 0 := by omega
      simp only [h4, hnz, ite_false, ite_true, add_zero] at hd ⊢
      exact hd
  · have h4 : ¬ coord.val < 4 := by omega
    simp only [hlt, h4, dite_false, ite_false]
    set offset := 1084 + 16 * (if lane < 26 then lane - 16 else lane - 17)
    by_cases hrange : offset ≤ coord.val ∧ coord.val < offset + (if lane = 28 then 12 else 16)
    · rw [if_pos hrange]
      have hm_eq : (coord.val - offset) / 4 % 4 = (coord.val - 1084) / 4 % 4 := by
        have hoff1 : 1084 ≤ offset := by dsimp only [offset]; omega
        have hoff2 : (offset - 1084) % 16 = 0 := by dsimp only [offset]; omega
        have hle : offset ≤ coord.val := hrange.1
        omega
      let m : Fin 4 := ⟨(coord.val - offset) / 4 % 4, by omega⟩
      have h1 : Deg (kindS ord fst m (physicalRow row)) (kindDeg m.val) :=
        kindS_deg_tight ord fst m (physicalRow row)
      have h2 : Deg (if inact row then kindS ord fst m (physicalRow 0) else qzeroS) (kindDeg m.val) := by
        split_ifs
        · exact kindS_deg_tight ord fst m (physicalRow 0)
        · exact deg_mono deg_zeroS (Nat.zero_le _)
      have hmul := deg_mul (deg_sub h1 h2) (deg_const (tower beta))
      have hd := (hmul ⟨(coord.val - offset) % 4, by omega⟩).trans (le_of_eq (add_zero _))
      change _ ≤ kindDeg ((coord.val - 1084) / 4 % 4)
      rw [← hm_eq]
      exact hd
    · rw [if_neg hrange]
      simp only [totalDegree_zero, Nat.zero_le]

/-! ### Representation theorems connecting `coverageEntryS` to `coverageColumn` -/

section RepFamily
variable {Ch : Type} (recOf : (Fin 10 → QM31) → Public Ch)
  (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (fst : Fin 56 → Fin 1024)
  (inact : Fin 1024 → Prop)
  (h_alpha : ∀ a, (recOf a).alpha = a) (h_shift : ∀ a, (recOf a).shift = nativeShiftCopy)
  (h_order : ∀ a, (recOf a).order = ord) (h_first : ∀ a, (recOf a).first = fst)
  (h_inact : ∀ a r, inactive (recOf a) r ↔ inact r)
include h_alpha

theorem semanticLinearS_rep (a : Fin 10 → QM31) (lane row round : ℕ) :
    Rep (alphaLimbs a) (semanticLinearS lane row round)
      (semanticLinear (recOf a) lane row round) := by
  unfold semanticLinearS semanticLinear
  have hsum : (List.ofFn fun j : Fin 10 =>
      if j.val < round then (recOf a).alpha j * semanticWeight lane j.val
      else if round < j.val ∧ bit row j.val then semanticWeight lane j.val else 0).sum =
      ∑ j : Fin 10, if j.val < round then (recOf a).alpha j * semanticWeight lane j.val
        else if round < j.val ∧ bit row j.val then semanticWeight lane j.val else 0 :=
    List.sum_ofFn
  rw [← hsum]
  apply rep_sum
  · simp
  · intro k h1 h2
    simp only [List.getElem_ofFn, h_alpha]
    split_ifs
    · exact rep_mul (rep_alpha a _) (rep_const _ _)
    · exact rep_const _ _
    · exact rep_zeroS _

theorem polyCoefficientS_rep (a : Fin 10 → QM31) (lane row round k : ℕ) :
    Rep (alphaLimbs a) (polyCoefficientS lane row round k)
      (polyCoefficient (recOf a) lane row round k) := by
  unfold polyCoefficientS polyCoefficient
  apply rep_add
  · split_ifs
    · exact rep_mul
        (rep_mul (rep_const _ _) (qpow_rep _ _ _ (semanticLinearS_rep recOf h_alpha a lane row round) _))
        (rep_const _ _)
    · exact rep_zeroS _
  · split_ifs
    · exact rep_const _ _
    · exact rep_zeroS _

theorem semanticPrefixS_rep (a : Fin 10 → QM31) (row round : ℕ) :
    Rep (alphaLimbs a) (semanticPrefixS row round)
      (semanticPrefix (recOf a) row round) := by
  unfold semanticPrefixS semanticPrefix
  have hprod : (List.ofFn fun j : Fin 10 =>
      if j.val < round then (if bit row j.val then (recOf a).alpha j else 1 - (recOf a).alpha j)
      else 1).prod =
      ∏ j : Fin 10, if j.val < round then
        (if bit row j.val then (recOf a).alpha j else 1 - (recOf a).alpha j) else 1 :=
    List.prod_ofFn
  rw [← hprod]
  apply rep_prod
  · simp
  · intro k h1 h2
    simp only [List.getElem_ofFn, h_alpha]
    split_ifs
    · exact rep_alpha a _
    · exact rep_sub (rep_const _ 1) (rep_alpha a _)
    · exact rep_const _ 1

theorem semanticsS_rep (a : Fin 10 → QM31) (lane row : ℕ) (coord : Fin 271) :
    Rep (alphaLimbs a) (semanticsS lane row coord) (semantics (recOf a) lane row coord) := by
  unfold semanticsS semantics
  by_cases hl : lane = 28
  · simp only [hl, ite_true]; exact rep_const _ _
  · simp only [hl, ite_false]
    by_cases hc : coord.val = 0
    · simp only [hc, ite_true]; exact rep_const _ _
    · simp only [hc, ite_false]
      refine rep_mul (rep_mul (semanticPrefixS_rep recOf h_alpha a row _) (rep_const _ _)) ?_
      apply rep_add
      · split_ifs
        · exact rep_zeroS _
        · exact polyCoefficientS_rep recOf h_alpha a lane row _ _
      · split_ifs
        · exact polyCoefficientS_rep recOf h_alpha a lane row _ _
        · exact rep_congr (rep_sub (rep_zeroS _) (polyCoefficientS_rep recOf h_alpha a lane row _ _))
            (zero_sub _)

include h_inact in
theorem balancedSemanticsS_rep (a : Fin 10 → QM31) (lane : ℕ) (row : Fin 1024) (coord : Fin 271) :
    Rep (alphaLimbs a) (balancedSemanticsS inact lane row coord)
      (balancedSemantics (recOf a) lane row coord) := by
  unfold balancedSemanticsS balancedSemantics
  by_cases hi : inact row
  · rw [if_pos hi, if_pos ((h_inact a row).mpr hi)]
    exact rep_sub (semanticsS_rep recOf h_alpha a lane row.val coord)
      (semanticsS_rep recOf h_alpha a lane 0 coord)
  · rw [if_neg hi, if_neg (fun h => hi ((h_inact a row).mp h))]
    exact semanticsS_rep recOf h_alpha a lane row.val coord

include h_shift h_order h_first h_inact in
theorem coverageEntryS_rep (a : Fin 10 → QM31) (coord j : Fin 1272) :
    eval (alphaLimbs a) (coverageEntryS ord fst inact coord j) =
      coverageColumn (recOf a) j coord := by
  unfold coverageEntryS coverageColumn
  rcases hcell : coverageCell j with ⟨lane, row, beta⟩
  dsimp only
  by_cases hlt : coord.val < 1084
  · rw [dif_pos hlt, dif_pos hlt, gm_limb]
    exact congrFun
      (rep_mul (balancedSemanticsS_rep recOf inact h_alpha h_inact a lane row ⟨coord.val / 4, by omega⟩)
        (rep_const _ (tower beta)))
      ⟨coord.val % 4, by omega⟩
  · rw [dif_neg hlt, dif_neg hlt]
    set offset := 1084 + 16 * (if lane < 26 then lane - 16 else lane - 17)
    by_cases hrange : offset ≤ coord.val ∧ coord.val < offset + (if lane = 28 then 12 else 16)
    · rw [if_pos hrange, if_pos hrange, gm_limb]
      let m : Fin 4 := ⟨(coord.val - offset) / 4 % 4, by omega⟩
      have hk1 := kindS_rep recOf ord fst h_alpha h_shift h_order h_first a m (physicalRow row)
      have hk2 : Rep (alphaLimbs a)
          (if inact row then kindS ord fst m (physicalRow 0) else qzeroS)
          (if inactive (recOf a) row then rawWeight (recOf a) ⟨1 + m.val, by omega⟩ 0 else 0) := by
        by_cases hi : inact row
        · rw [if_pos hi, if_pos ((h_inact a row).mpr hi)]
          exact kindS_rep recOf ord fst h_alpha h_shift h_order h_first a m (physicalRow 0)
        · rw [if_neg hi, if_neg (fun h => hi ((h_inact a row).mp h))]
          exact rep_zeroS _
      exact congrFun (rep_mul (rep_sub hk1 hk2) (rep_const _ (tower beta)))
        ⟨(coord.val - offset) % 4, by omega⟩
    · rw [if_neg hrange, if_neg hrange, map_zero]

include h_shift h_order h_first h_inact in
/-- Concrete row-wise Schwartz-Zippel refusal bound for `round_guard3` (`GuardModel.earlySearch`):
given a layout-preserving record family `recOf` and a single witness `a₀` satisfying
`scheduledChart (coverageColumn (recOf a₀))` and `inactive (recOf a₀) 0`, the failure fraction
over any finite box `S^(10*4)` is at most `13770396 / |S|` (`≈ 0.006412` at `S = M31`). -/
theorem earlySearch_fail_fraction_of_witness
    (a₀ : Fin 10 → QM31)
    (hinact0 : inactive (recOf a₀) 0)
    (hwit : PTOP.EndLink.scheduledChart (coverageColumn (recOf a₀)))
    (S : Finset M31) (T : Finset (Fin (10 * 4) → M31))
    (hTS : T ⊆ Fintype.piFinset (fun _ => S))
    (hT : ∀ w ∈ T, ¬ earlySearch (recOf (alphaOf w))) :
    (T.card : NNRat) / (S.card ^ (10 * 4) : NNRat) ≤
      (13770396 : NNRat) / (S.card : NNRat) := by
  let M : Matrix (Fin 1272) (Fin 1272) (MvPolynomial (Fin (10 * 4)) M31) :=
    Matrix.of fun coord j => rename vEquiv (coverageEntryS ord fst inact coord j)
  have hdeg : ∀ i j, (M i j).totalDegree ≤ coverageRowDegNat i.val := fun i j =>
    (totalDegree_rename_le _ _).trans (coverageEntryS_deg ord fst inact i j)
  have hmap : ∀ w : Fin (10 * 4) → M31,
      (fun j i => eval w (M i j)) = coverageColumn (recOf (alphaOf w)) := by
    intro w; funext j coord
    change eval w (rename vEquiv (coverageEntryS ord fst inact coord j)) = _
    rw [eval_rename, ← alphaLimbs_alphaOf]
    exact coverageEntryS_rep recOf ord fst inact h_alpha h_shift h_order h_first h_inact
      (alphaOf w) coord j
  let w₀ : Fin (10 * 4) → M31 := (alphaLimbs a₀) ∘ vEquiv.symm
  have hw₀ : alphaOf w₀ = a₀ := by
    funext i
    simp only [w₀, alphaOf, Function.comp, Equiv.symm_apply_apply, alphaLimbs]
    exact ofLimb_limb (a₀ i)
  have hwit' : PTOP.EndLink.scheduledChart (fun j i => eval w₀ (M i j)) := by
    rw [hmap, hw₀]; exact hwit
  have hinact_all : ∀ w, inactive (recOf (alphaOf w)) 0 := fun w =>
    (h_inact (alphaOf w) 0).mpr ((h_inact a₀ 0).mp hinact0)
  have hT' : ∀ w ∈ T, ¬ PTOP.EndLink.scheduledChart (fun j i => eval w (M i j)) := by
    intro w hw hsc
    rw [hmap] at hsc
    exact hT w hw ⟨hinact_all w, hsc⟩
  have hbound := scheduledChart_fail_fraction_rows M (fun i => coverageRowDegNat i.val)
    hdeg w₀ hwit' S T hTS hT'
  have hsum : (∑ m : Fin 1272, ∑ i : Fin (m.val + 1), coverageRowDegNat i.val : NNRat) = 13770396 := by
    exact_mod_cast coverageRowDeg_leading_sum
  simpa [hsum] using hbound

end RepFamily

#print axioms totalDegree_det_le_rows
#print axioms scheduledChart_fail_fraction_rows
#print axioms coverageRowDeg_leading_sum
#print axioms coverageEntryS_deg
#print axioms coverageEntryS_rep
#print axioms earlySearch_fail_fraction_of_witness
end AspisRefine.CompleteV2Guard
