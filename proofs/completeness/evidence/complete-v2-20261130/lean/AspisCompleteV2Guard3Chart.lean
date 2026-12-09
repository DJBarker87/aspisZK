import AspisCompleteV2GuardAudit
import AspisCompleteV2ColumnDegree
import Mathlib.LinearAlgebra.Matrix.Block

/-! Exact leading-principal-minor characterization of `PTOP.EndLink.scheduledChart`
(the unpivoted Gaussian elimination / LU test used in `round_guard3`, i.e., `GuardModel.earlySearch`)
and the resulting generic Schwartz-Zippel refusal bound over any finite box `S^k`.
No source bridge or uncertified coverage-column witness is assumed here. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AspisRefine.CompleteV2Guard
open MvPolynomial

/-- Leading `m × m` principal submatrix (row `i`, col `j` = `columns j i`). -/
def leadingSubmatrix {k : Type*} {n : ℕ} (columns : Fin n → Fin n → k) (m : ℕ) (hm : m ≤ n) :
    Matrix (Fin m) (Fin m) k :=
  fun i j => columns ⟨j.val, by omega⟩ ⟨i.val, by omega⟩

private def elimStep {k : Type*} [Field k] {n : ℕ} (piv : Fin n → Fin n → k)
    (v : Fin n → k) (p : Fin n) : Fin n → k :=
  fun j => if p.val ≤ j.val then v j - v p * piv p j else v j

private def elimPrefix {k : Type*} [Field k] {n : ℕ} (piv : Fin n → Fin n → k)
    (v : Fin n → k) : (m : ℕ) → m ≤ n → (Fin n → k)
  | 0, _ => v
  | m + 1, hm => elimStep piv (elimPrefix piv v m (by omega)) ⟨m, by omega⟩

private theorem elimPrefix_eq_foldl {k : Type*} [Field k] {n : ℕ} (piv : Fin n → Fin n → k)
    (v : Fin n → k) (m : ℕ) (hm : m ≤ n) :
    (List.finRange m).foldl (fun acc (p : Fin m) =>
      fun j => if p.val ≤ j.val then acc j - acc ⟨p.val, by omega⟩ * piv ⟨p.val, by omega⟩ j else acc j) v =
    elimPrefix piv v m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    rfl

private theorem elimPrefix_congr {k : Type*} [Field k] {n : ℕ} (piv₁ piv₂ : Fin n → Fin n → k)
    (v : Fin n → k) (m : ℕ) (hm : m ≤ n)
    (h : ∀ p : Fin n, p.val < m → piv₁ p = piv₂ p) :
    elimPrefix piv₁ v m hm = elimPrefix piv₂ v m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext j
    simp only [elimPrefix, elimStep]
    rw [ih (by omega) (fun p hp => h p (by omega)), h ⟨m, by omega⟩ (Nat.lt_succ_self m)]

private theorem elimPrefix_lt_zero {k : Type*} [Field k] {n : ℕ} (piv : Fin n → Fin n → k)
    (v : Fin n → k) (m : ℕ) (hm : m ≤ n)
    (hdiag : ∀ p : Fin n, p.val < m → piv p p = 1) :
    ∀ j : Fin n, j.val < m → elimPrefix piv v m hm j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    simp only [elimPrefix, elimStep]
    by_cases hjm : j.val < m
    · rw [if_neg (by omega)]
      exact ih (by omega) (fun p hp => hdiag p (by omega)) j hjm
    · have heq : j = ⟨m, by omega⟩ := Fin.ext (show j.val = m by omega)
      rw [heq, if_pos (le_refl _), hdiag ⟨m, by omega⟩ (Nat.lt_succ_self m), mul_one, sub_self]

private theorem elimPrefix_eq_sub_sum {k : Type*} [Field k] {n : ℕ} (piv : Fin n → Fin n → k)
    (v : Fin n → k) (m : ℕ) (hm : m ≤ n)
    (hzero : ∀ p j : Fin n, p.val < m → j.val < p.val → piv p j = 0) :
    ∃ coeff : Fin m → k, ∀ j : Fin n,
      elimPrefix piv v m hm j = v j - ∑ p : Fin m, coeff p * piv ⟨p.val, by omega⟩ j := by
  induction m with
  | zero => exact ⟨fun p => Fin.elim0 p, fun j => by simp [elimPrefix]⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih (by omega) (fun p j hp hj => hzero p j (by omega) hj)
    let cm : k := elimPrefix piv v m (by omega) ⟨m, by omega⟩
    refine ⟨Fin.snoc c cm, fun j => ?_⟩
    simp only [elimPrefix, elimStep]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    by_cases hmj : m ≤ j.val
    · rw [if_pos hmj, hc j]; ring
    · rw [if_neg hmj, hc j, hzero ⟨m, by omega⟩ j (Nat.lt_succ_self m) (show j.val < m by omega), mul_zero, add_zero]

private theorem sum_fin_eq_of_zero_ge {α : Type*} [AddCommMonoid α] {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (f : Fin n → α) (h0 : ∀ p : Fin n, m ≤ p.val → f p = 0) :
    ∑ p : Fin n, f p = ∑ p : Fin m, f ⟨p.val, by omega⟩ := by
  rw [← Finset.sum_filter_of_ne (p := fun p : Fin n => p.val < m)]
  · symm
    refine Finset.sum_bij (fun (p : Fin m) _ => (⟨p.val, by omega⟩ : Fin n))
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.isLt⟩)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun q hq => ⟨⟨q.val, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  · intro x _ hx
    by_contra hlt
    exact hx (h0 x (by omega))

private theorem leading_lu_of_prefix {k : Type*} [Field k] {n : ℕ}
    (columns piv : Fin n → Fin n → k) (m : ℕ) (hm : m ≤ n)
    (hpiv : ∀ d : Fin m,
      let w := elimPrefix piv (columns ⟨d.val, by omega⟩) d.val (by omega)
      w ⟨d.val, by omega⟩ ≠ 0 ∧
      piv ⟨d.val, by omega⟩ = fun j =>
        if d.val ≤ j.val then (w ⟨d.val, by omega⟩)⁻¹ * w j else w j) :
    (∀ d : Fin m, (∀ j : Fin n, j.val < d.val → piv ⟨d.val, by omega⟩ j = 0) ∧
      piv ⟨d.val, by omega⟩ ⟨d.val, by omega⟩ = 1) ∧
    (leadingSubmatrix columns m hm).det ≠ 0 := by
  have htri : ∀ d : Fin m, (∀ j : Fin n, j.val < d.val → piv ⟨d.val, by omega⟩ j = 0) ∧
      piv ⟨d.val, by omega⟩ ⟨d.val, by omega⟩ = 1 := by
    intro ⟨d, hd⟩
    induction d using Nat.strong_induction_on with
    | h d ih =>
      obtain ⟨hne, hdef⟩ := hpiv ⟨d, hd⟩
      have hdiag : ∀ p : Fin n, p.val < d → piv p p = 1 := fun p hp => (ih p.val hp (by omega)).2
      have hw0 := elimPrefix_lt_zero piv (columns ⟨d, by omega⟩) d (by omega) hdiag
      constructor
      · intro j hj; simp only at hj; rw [hdef]; simp only [if_neg (by omega : ¬ d ≤ j.val)]; exact hw0 j hj
      · rw [hdef]; simp only [if_pos (le_refl d)]; exact inv_mul_cancel₀ hne
  refine ⟨htri, ?_⟩
  have hcol_lu : ∀ d : Fin m, ∃ (u : Fin m → k), u d ≠ 0 ∧ (∀ p : Fin m, d.val < p.val → u p = 0) ∧
      ∀ j : Fin n, columns ⟨d.val, by omega⟩ j = ∑ p : Fin m, piv ⟨p.val, by omega⟩ j * u p := by
    intro d
    obtain ⟨hne, hdef⟩ := hpiv d
    set w := elimPrefix piv (columns ⟨d.val, by omega⟩) d.val (by omega)
    obtain ⟨c, hc⟩ := elimPrefix_eq_sub_sum piv (columns ⟨d.val, by omega⟩) d.val (by omega)
      (fun p j hp hj => (htri ⟨p.val, by omega⟩).1 j hj)
    let u : Fin m → k := fun p =>
      if hp : p.val < d.val then c ⟨p.val, hp⟩
      else if p = d then w ⟨d.val, by omega⟩ else 0
    refine ⟨u, ?_, ?_, fun j => ?_⟩
    · simp only [u, dif_neg (lt_irrefl d.val), if_pos rfl]; exact hne
    · intro p hp
      simp only [u, dif_neg (by omega : ¬ p.val < d.val), if_neg (show p ≠ d from fun e => by rw [e] at hp; omega)]
    · have hw_eq : w j = piv ⟨d.val, by omega⟩ j * w ⟨d.val, by omega⟩ := by
        rw [hdef]; dsimp only
        by_cases hdj : d.val ≤ j.val
        · rw [if_pos hdj, mul_comm ((w ⟨d.val, by omega⟩)⁻¹), mul_assoc, inv_mul_cancel₀ hne, mul_one]
        · have hw0 : w j = 0 := elimPrefix_lt_zero piv (columns ⟨d.val, by omega⟩) d.val (by omega)
            (fun p hp => (htri ⟨p.val, by omega⟩).2) j (by omega)
          rw [if_neg hdj, hw0, zero_mul]
      have h1 : ∀ p : Fin m, piv ⟨p.val, by omega⟩ j * u p =
          (if hp : p.val < d.val then c ⟨p.val, hp⟩ * piv ⟨p.val, by omega⟩ j else 0) +
          (if p = d then piv ⟨d.val, by omega⟩ j * w ⟨d.val, by omega⟩ else 0) := by
        intro p
        by_cases hp : p.val < d.val
        · have hne' : p ≠ d := fun e => by rw [e] at hp; omega
          dsimp only [u]; rw [dif_pos hp, dif_pos hp, if_neg hne', add_zero]; ring
        · by_cases heq : p = d
          · subst heq; simp only [u, dif_neg hp, if_pos rfl, zero_add]; rfl
          · simp only [u, dif_neg hp, if_neg heq, mul_zero, add_zero]
      have hsum : ∑ p : Fin m, piv ⟨p.val, by omega⟩ j * u p =
          (∑ p : Fin d.val, c p * piv ⟨p.val, by omega⟩ j) + piv ⟨d.val, by omega⟩ j * w ⟨d.val, by omega⟩ := by
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        congr 1
        rw [sum_fin_eq_of_zero_ge d.val (by omega)
          (fun p : Fin m => if hp : p.val < d.val then c ⟨p.val, hp⟩ * piv ⟨p.val, by omega⟩ j else 0)
          (fun p hp => by simp [show ¬ p.val < d.val by omega])]
        refine Finset.sum_congr rfl fun p _ => by simp [p.isLt]
      rw [hsum, ← hw_eq]; dsimp only [w]; rw [hc j]; ring
  choose u hu_ne hu_zero hu_eq using hcol_lu
  let L : Matrix (Fin m) (Fin m) k := fun i p => piv ⟨p.val, by omega⟩ ⟨i.val, by omega⟩
  let U : Matrix (Fin m) (Fin m) k := fun p j => u j p
  have hmul : leadingSubmatrix columns m hm = L * U := by
    ext i j
    simp only [leadingSubmatrix, Matrix.mul_apply, L, U]
    exact hu_eq j ⟨i.val, by omega⟩
  rw [hmul, Matrix.det_mul]
  have hL : L.det = 1 := by
    rw [Matrix.det_of_lowerTriangular]
    · exact Finset.prod_eq_one (fun i _ => (htri i).2)
    · intro i j hij; exact (htri j).1 ⟨i.val, by omega⟩ hij
  have hU : U.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular]
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => hu_ne i)
    · intro i j hij; exact hu_zero j i hij
  rw [hL, one_mul]; exact hU

/-- Exact characterization of `PTOP.EndLink.scheduledChart`: unpivoted Gaussian elimination
succeeds if and only if every leading `m × m` principal submatrix (`m ≤ n`) has nonzero determinant. -/
theorem scheduledChart_iff_det_leading_ne_zero {k : Type*} [Field k] {n : ℕ}
    (columns : Fin n → Fin n → k) :
    PTOP.EndLink.scheduledChart columns ↔
      ∀ (m : ℕ) (hm : m ≤ n), (leadingSubmatrix columns m hm).det ≠ 0 := by
  constructor
  · rintro ⟨piv, hpiv⟩ m hm
    refine (leading_lu_of_prefix columns piv m hm fun d => ?_).2
    have hd := hpiv ⟨d.val, by omega⟩
    rwa [elimPrefix_eq_foldl piv (columns ⟨d.val, by omega⟩) d.val (by omega)] at hd
  · intro hdet
    suffices ∀ (m : ℕ) (hm : m ≤ n), ∃ piv : Fin n → Fin n → k, ∀ d : Fin m,
        let w := elimPrefix piv (columns ⟨d.val, by omega⟩) d.val (by omega)
        w ⟨d.val, by omega⟩ ≠ 0 ∧
        piv ⟨d.val, by omega⟩ = fun j =>
          if d.val ≤ j.val then (w ⟨d.val, by omega⟩)⁻¹ * w j else w j by
      obtain ⟨piv, hpiv⟩ := this n (le_refl n)
      refine ⟨piv, fun d => ?_⟩
      rw [elimPrefix_eq_foldl piv (columns d) d.val (by omega)]
      exact hpiv d
    intro m hm
    induction m with
    | zero => exact ⟨fun _ _ => 0, fun d => Fin.elim0 d⟩
    | succ m ih =>
      obtain ⟨piv, hpiv⟩ := ih (by omega)
      obtain ⟨htri, _⟩ := leading_lu_of_prefix columns piv m (by omega) hpiv
      set w := elimPrefix piv (columns ⟨m, by omega⟩) m (by omega)
      have hw_ne : w ⟨m, by omega⟩ ≠ 0 := by
        intro hw0
        obtain ⟨c, hc⟩ := elimPrefix_eq_sub_sum piv (columns ⟨m, by omega⟩) m (by omega)
          (fun p j hp hj => (htri ⟨p.val, by omega⟩).1 j hj)
        have hcol_lu : ∀ d : Fin m, ∃ (u : Fin m → k), (∀ p : Fin m, d.val < p.val → u p = 0) ∧
            ∀ j : Fin n, columns ⟨d.val, by omega⟩ j = ∑ p : Fin m, piv ⟨p.val, by omega⟩ j * u p := by
          intro d
          obtain ⟨hne, hdef⟩ := hpiv d
          set wd := elimPrefix piv (columns ⟨d.val, by omega⟩) d.val (by omega)
          obtain ⟨cd, hcd⟩ := elimPrefix_eq_sub_sum piv (columns ⟨d.val, by omega⟩) d.val (by omega)
            (fun p j hp hj => (htri ⟨p.val, by omega⟩).1 j hj)
          let u : Fin m → k := fun p =>
            if hp : p.val < d.val then cd ⟨p.val, hp⟩
            else if p = d then wd ⟨d.val, by omega⟩ else 0
          refine ⟨u, fun p hp => ?_, fun j => ?_⟩
          · simp only [u, dif_neg (by omega : ¬ p.val < d.val), if_neg (show p ≠ d from fun e => by rw [e] at hp; omega)]
          · have hwd_eq : wd j = piv ⟨d.val, by omega⟩ j * wd ⟨d.val, by omega⟩ := by
              rw [hdef]; dsimp only
              by_cases hdj : d.val ≤ j.val
              · rw [if_pos hdj, mul_comm ((wd ⟨d.val, by omega⟩)⁻¹), mul_assoc, inv_mul_cancel₀ hne, mul_one]
              · have hw0' : wd j = 0 := elimPrefix_lt_zero piv (columns ⟨d.val, by omega⟩) d.val (by omega)
                  (fun p hp => (htri ⟨p.val, by omega⟩).2) j (by omega)
                rw [if_neg hdj, hw0', zero_mul]
            have h1 : ∀ p : Fin m, piv ⟨p.val, by omega⟩ j * u p =
                (if hp : p.val < d.val then cd ⟨p.val, hp⟩ * piv ⟨p.val, by omega⟩ j else 0) +
                (if p = d then piv ⟨d.val, by omega⟩ j * wd ⟨d.val, by omega⟩ else 0) := by
              intro p
              by_cases hp : p.val < d.val
              · have hne' : p ≠ d := fun e => by rw [e] at hp; omega
                dsimp only [u]; rw [dif_pos hp, dif_pos hp, if_neg hne', add_zero]; ring
              · by_cases heq : p = d
                · subst heq; simp only [u, dif_neg hp, if_pos rfl, zero_add]; rfl
                · simp only [u, dif_neg hp, if_neg heq, mul_zero, add_zero]
            have hsum : ∑ p : Fin m, piv ⟨p.val, by omega⟩ j * u p =
                (∑ p : Fin d.val, cd p * piv ⟨p.val, by omega⟩ j) + piv ⟨d.val, by omega⟩ j * wd ⟨d.val, by omega⟩ := by
              simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              congr 1
              rw [sum_fin_eq_of_zero_ge d.val (by omega)
                (fun p : Fin m => if hp : p.val < d.val then cd ⟨p.val, hp⟩ * piv ⟨p.val, by omega⟩ j else 0)
                (fun p hp => by simp [show ¬ p.val < d.val by omega])]
              refine Finset.sum_congr rfl fun p _ => by simp [p.isLt]
            rw [hsum, ← hwd_eq]; dsimp only [wd]; rw [hcd j]; ring
        choose u hu_zero hu_eq using hcol_lu
        let L : Matrix (Fin (m + 1)) (Fin (m + 1)) k := fun i p =>
          if hp : p.val < m then piv ⟨p.val, by omega⟩ ⟨i.val, by omega⟩
          else if i = p then 1 else 0
        let U : Matrix (Fin (m + 1)) (Fin (m + 1)) k := fun p j =>
          if hj : j.val < m then
            if hp : p.val < m then u ⟨j.val, hj⟩ ⟨p.val, hp⟩ else 0
          else
            if hp : p.val < m then c ⟨p.val, hp⟩ else 0
        have hmul : leadingSubmatrix columns (m + 1) hm = L * U := by
          ext i j
          simp only [leadingSubmatrix, Matrix.mul_apply]
          dsimp only [L, U]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Fin.is_lt, dite_true, lt_irrefl, dite_false]
          by_cases hj : j.val < m
          · simp only [hj, dite_true, mul_zero, add_zero]
            exact hu_eq ⟨j.val, hj⟩ ⟨i.val, by omega⟩
          · have hj_eq : j.val = m := by omega
            simp only [hj, dite_false, mul_zero, add_zero]
            have hwi : w ⟨i.val, by omega⟩ = 0 := by
              by_cases him : i.val < m
              · exact elimPrefix_lt_zero piv (columns ⟨m, by omega⟩) m (by omega)
                  (fun p hp => (htri ⟨p.val, by omega⟩).2) ⟨i.val, by omega⟩ him
              · have hi_eq : (⟨i.val, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext (show i.val = m by have := i.isLt; omega)
                rw [hi_eq]; exact hw0
            have hci : w ⟨i.val, by omega⟩ =
                columns ⟨m, by omega⟩ ⟨i.val, by omega⟩ - ∑ p : Fin m, c p * piv ⟨p.val, by omega⟩ ⟨i.val, by omega⟩ :=
              hc ⟨i.val, by omega⟩
            rw [hwi] at hci
            have hcol : columns ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ =
                ∑ p : Fin m, c p * piv ⟨p.val, by omega⟩ ⟨i.val, by omega⟩ := by
              have : (⟨j.val, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext hj_eq
              rw [this]; exact eq_of_sub_eq_zero hci.symm
            rw [hcol]
            exact Finset.sum_congr rfl fun p _ => mul_comm _ _
        have hU0 : U.det = 0 := by
          rw [Matrix.det_of_upperTriangular]
          · exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last m)) (by simp [U])
          · intro i j hij
            by_cases hj : j.val < m
            · by_cases hip : i.val < m
              · simp only [U, hj, hip, dite_true]; exact hu_zero ⟨j.val, hj⟩ ⟨i.val, hip⟩ hij
              · simp [U, hj, hip]
            · have : j.val < i.val := hij; have := i.isLt; omega
        exact hdet (m + 1) hm (by rw [hmul, Matrix.det_mul, hU0, mul_zero])
      let piv' : Fin n → Fin n → k := fun d =>
        if d.val = m then (fun j => if m ≤ j.val then (w ⟨m, by omega⟩)⁻¹ * w j else w j)
        else piv d
      refine ⟨piv', fun d => ?_⟩
      have hcongr : ∀ p : Fin n, p.val < d.val → piv' p = piv p := fun p hp => by
        simp only [piv', if_neg (by omega : p.val ≠ m)]
      rw [elimPrefix_congr piv' piv _ d.val (by omega) hcongr]
      by_cases hdm : d.val < m
      · have hne_m : d.val ≠ m := by omega
        simp only [piv', if_neg hne_m]
        exact hpiv ⟨d.val, hdm⟩
      · have hd_eq : d.val = m := by omega
        cases d with
        | mk dv hdv =>
          simp only at hd_eq
          subst hd_eq
          simp only [piv', ite_true]
          exact ⟨hw_ne, by funext j; rfl⟩

/-- Exact reduction of `round_guard3` (`PTOP.GuardModel.earlySearch c`) to leading principal minors
of `coverageColumn c` plus `inactive c 0`. -/
theorem earlySearch_iff_leading_det {Ch : Type} (c : PTOP.GuardModel.Public Ch) :
    PTOP.GuardModel.earlySearch c ↔
      PTOP.GuardModel.inactive c 0 ∧
      ∀ (m : ℕ) (hm : m ≤ 1272), (leadingSubmatrix (PTOP.GuardModel.coverageColumn c) m hm).det ≠ 0 := by
  unfold PTOP.GuardModel.earlySearch
  rw [scheduledChart_iff_det_leading_ne_zero]

/-- Generic Schwartz-Zippel bound for `scheduledChart`: given a polynomial matrix `M` with
column degrees `D` and a single witness `x₀` where `scheduledChart` holds, the failure fraction
over any finite box `S^k` is at most `(∑ m : Fin n, ∑ j : Fin (m.val + 1), D j) / |S|`. -/
theorem scheduledChart_fail_fraction {F : Type} [Field F] [DecidableEq F] {k n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) F))
    (D : Fin n → ℕ) (hdeg : ∀ i j, (M i j).totalDegree ≤ D j)
    (x₀ : Fin k → F) (hwit : PTOP.EndLink.scheduledChart (fun j i => eval x₀ (M i j)))
    (S : Finset F) (T : Finset (Fin k → F)) (hTS : T ⊆ Fintype.piFinset (fun _ => S))
    (hT : ∀ x ∈ T, ¬ PTOP.EndLink.scheduledChart (fun j i => eval x (M i j))) :
    (T.card : NNRat) / (S.card ^ k : NNRat) ≤
      (∑ m : Fin n, ∑ j : Fin (m.val + 1), D ⟨j.val, by omega⟩ : NNRat) / (S.card : NNRat) := by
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
  have hsub_deg : ∀ m : Fin n, (subM m).det.totalDegree ≤ ∑ j : Fin (m.val + 1), D ⟨j.val, by omega⟩ := by
    intro m
    exact totalDegree_det_le_columns (subM m) (fun j => D ⟨j.val, by omega⟩) (fun i j => hdeg _ _)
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
      (∑ j : Fin (m.val + 1), D ⟨j.val, by omega⟩ : NNRat) / (S.card : NNRat) := by
    intro m
    have h1 := MvPolynomial.schwartz_zippel_totalDegree (hsub_ne m) S
    have h2 : ((Zm m).card : NNRat) / (S.card ^ k : NNRat) ≤
        (((subM m).det.totalDegree : ℕ) : NNRat) / (S.card : NNRat) := by
      simpa [Zm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1
    refine h2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast hsub_deg m
  calc (T.card : NNRat) / (S.card ^ k : NNRat)
      ≤ ((∑ m : Fin n, (Zm m).card : ℕ) : NNRat) / (S.card ^ k : NNRat) := by
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
    _ = ∑ m : Fin n, ((Zm m).card : NNRat) / (S.card ^ k : NNRat) := by
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ m : Fin n, (∑ j : Fin (m.val + 1), D ⟨j.val, by omega⟩ : NNRat) / (S.card : NNRat) :=
        Finset.sum_le_sum fun m _ => hsz m
    _ = (∑ m : Fin n, ∑ j : Fin (m.val + 1), D ⟨j.val, by omega⟩ : NNRat) / (S.card : NNRat) := by
        rw [← Finset.sum_div]

#print axioms scheduledChart_iff_det_leading_ne_zero
#print axioms earlySearch_iff_leading_det
#print axioms scheduledChart_fail_fraction
end AspisRefine.CompleteV2Guard
