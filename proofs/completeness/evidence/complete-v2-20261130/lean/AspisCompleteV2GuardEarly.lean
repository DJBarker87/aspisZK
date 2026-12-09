import AspisCompleteV2GuardExtra
import GuardModelDefs

/-! COMPLETENESS row 15, guard refusals, part 3 (30 November 2026): early16 entries as
polynomials in the challenge coordinates, with degree bounds, STRUCTURALLY (by the construction
of the weights, nothing expanded). Status: target not yet established.

The early16 guard (`GuardModel.early16 c = covered c 16`) reads columns k < 16 of
`GuardModel.raw c r`: the four M31 limbs of `rawWeight c kind r` for kinds 1, 2, 3 (MLE weights at
the three claim points) and 4 (the extra two-univariate coefficient functional).
* `weight1_eq`: kind 1 is `∏ i, (if row i then alpha i else 1 - alpha i)`;
  `weight4_eq`: kind 4 is `∑_{i<28} (d_i * alpha_8^i + d_{28+i} * alpha_9^i)` with public 0/1
  constants `d`.
* `kind1_poly`, `kind4_poly`: each is the evaluation at the challenge limbs of a QM31-valued
  polynomial vector (`qmulS`, generic coordinates) whose limbs have total degree <= 10 and <= 27.
* Kinds 2 and 3 use the record's `shift` maps: `kindShift_poly` gives degree <= 10 * ds under the
  named hypothesis `ShiftPoly ds` (each coordinate of each shifted point is the evaluation of a
  limb-polynomial vector of degree <= ds). The concrete successor / xor12 maps of the issued
  record are not attached here.
Variables: `(i, l) : Fin 10 × Fin 4` is limb l of `alpha i`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CompleteV2Guard
open MvPolynomial FieldInstance54
attribute [local instance] Classical.propDecidable

abbrev V := Fin 10 × Fin 4
abbrev PV := MvPolynomial V M31

/-! ### Generic coordinate vectors over `PV` -/

def qaddS (x y : Fin 4 → PV) : Fin 4 → PV := fun i => x i + y i
def qsubS (x y : Fin 4 → PV) : Fin 4 → PV := fun i => x i - y i
def qconstS (z : QM31) : Fin 4 → PV := fun i => C (limb z i)
def qzeroS : Fin 4 → PV := fun _ => 0

/-- Evaluation of a symbolic vector. -/
def evS (w : V → M31) (x : Fin 4 → PV) : Fin 4 → M31 := fun i => eval w (x i)

theorem limb_add (x y : QM31) : limb (x + y) = fun i => limb x i + limb y i := by
  funext i; fin_cases i <;> rfl

theorem limb_sub (x y : QM31) : limb (x - y) = fun i => limb x i - limb y i := by
  funext i; fin_cases i <;> rfl

theorem evS_add (w : V → M31) (x y : Fin 4 → PV) :
    evS w (qaddS x y) = fun i => evS w x i + evS w y i := by
  funext i; simp [evS, qaddS]

theorem evS_sub (w : V → M31) (x y : Fin 4 → PV) :
    evS w (qsubS x y) = fun i => evS w x i - evS w y i := by
  funext i; simp [evS, qsubS]

theorem evS_mul (w : V → M31) (x y : Fin 4 → PV) :
    evS w (qmul x y) = qmul (evS w x) (evS w y) :=
  qmul_map (eval w) x y

theorem evS_const (w : V → M31) (z : QM31) : evS w (qconstS z) = limb z := by
  funext i; simp [evS, qconstS]

/-- `limb` turns the symbolic operations into QM31 operations. -/
def Rep (w : V → M31) (x : Fin 4 → PV) (z : QM31) : Prop := evS w x = limb z

theorem rep_add {w : V → M31} {x y : Fin 4 → PV} {a b : QM31} (hx : Rep w x a) (hy : Rep w y b) :
    Rep w (qaddS x y) (a + b) := by
  unfold Rep at *; rw [evS_add, hx, hy, limb_add]

theorem rep_sub {w : V → M31} {x y : Fin 4 → PV} {a b : QM31} (hx : Rep w x a) (hy : Rep w y b) :
    Rep w (qsubS x y) (a - b) := by
  unfold Rep at *; rw [evS_sub, hx, hy, limb_sub]

theorem rep_mul {w : V → M31} {x y : Fin 4 → PV} {a b : QM31} (hx : Rep w x a) (hy : Rep w y b) :
    Rep w (qmul x y) (a * b) := by
  unfold Rep at *; rw [evS_mul, hx, hy, qmul_limb]

theorem rep_const (w : V → M31) (z : QM31) : Rep w (qconstS z) z := evS_const w z

/-- Degree bound on all four limbs. -/
def Deg (x : Fin 4 → PV) (d : ℕ) : Prop := ∀ i, (x i).totalDegree ≤ d

theorem deg_mono {x : Fin 4 → PV} {a b : ℕ} (h : Deg x a) (hab : a ≤ b) : Deg x b :=
  fun i => (h i).trans hab

theorem deg_add {x y : Fin 4 → PV} {d : ℕ} (hx : Deg x d) (hy : Deg y d) : Deg (qaddS x y) d :=
  fun i => (totalDegree_add _ _).trans (max_le (hx i) (hy i))

theorem deg_sub {x y : Fin 4 → PV} {d : ℕ} (hx : Deg x d) (hy : Deg y d) : Deg (qsubS x y) d :=
  fun i => (totalDegree_sub _ _).trans (max_le (hx i) (hy i))

theorem deg_const (z : QM31) : Deg (qconstS z) 0 := fun i => by simp [qconstS]

theorem deg_mul {x y : Fin 4 → PV} {a b : ℕ} (hx : Deg x a) (hy : Deg y b) :
    Deg (qmul x y) (a + b) := by
  have hm : ∀ i j, (x i * y j).totalDegree ≤ a + b :=
    fun i j => (totalDegree_mul _ _).trans (Nat.add_le_add (hx i) (hy j))
  have hadd : ∀ p q : PV, p.totalDegree ≤ a + b → q.totalDegree ≤ a + b →
      (p + q).totalDegree ≤ a + b := fun p q hp hq => (totalDegree_add p q).trans (max_le hp hq)
  have hsub : ∀ p q : PV, p.totalDegree ≤ a + b → q.totalDegree ≤ a + b →
      (p - q).totalDegree ≤ a + b := fun p q hp hq => (totalDegree_sub p q).trans (max_le hp hq)
  intro i
  fin_cases i
  · exact hadd _ _ (hsub _ _ (hm _ _) (hm _ _))
      (hsub _ _ (hadd _ _ (hsub _ _ (hm _ _) (hm _ _)) (hsub _ _ (hm _ _) (hm _ _)))
        (hadd _ _ (hm _ _) (hm _ _)))
  · exact hadd _ _ (hadd _ _ (hm _ _) (hm _ _))
      (hadd _ _ (hadd _ _ (hadd _ _ (hm _ _) (hm _ _)) (hadd _ _ (hm _ _) (hm _ _)))
        (hsub _ _ (hm _ _) (hm _ _)))
  · exact hadd _ _ (hsub _ _ (hm _ _) (hm _ _)) (hsub _ _ (hm _ _) (hm _ _))
  · exact hadd _ _ (hadd _ _ (hm _ _) (hm _ _)) (hadd _ _ (hm _ _) (hm _ _))

/-- Symbolic product of a list of vectors. -/
def qprodS : List (Fin 4 → PV) → Fin 4 → PV
  | [] => qconstS 1
  | x :: xs => qmul x (qprodS xs)

theorem rep_prod {w : V → M31} :
    ∀ (xs : List (Fin 4 → PV)) (zs : List QM31), xs.length = zs.length →
      (∀ k (h1 : k < xs.length) (h2 : k < zs.length), Rep w (xs[k]'h1) (zs[k]'h2)) →
      Rep w (qprodS xs) zs.prod
  | [], [], _, _ => by simpa [qprodS] using rep_const w 1
  | x :: xs, z :: zs, hl, h => by
    simp only [qprodS, List.prod_cons]
    exact rep_mul (h 0 (by simp) (by simp))
      (rep_prod xs zs (by simpa using hl) (fun k h1 h2 => h (k+1) (by simpa using h1) (by simpa using h2)))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem deg_prod (d : ℕ) : ∀ (xs : List (Fin 4 → PV)), (∀ x ∈ xs, Deg x d) →
    Deg (qprodS xs) (xs.length * d)
  | [], _ => by simpa [qprodS] using deg_const 1
  | x :: xs, h => by
    have h1 := h x (by simp)
    have h2 := deg_prod d xs (fun y hy => h y (by simp [hy]))
    refine deg_mono (deg_mul h1 h2) ?_
    simp [List.length_cons]; ring_nf; omega

/-- Symbolic sum of a list of vectors. -/
def qsumS : List (Fin 4 → PV) → Fin 4 → PV
  | [] => qzeroS
  | x :: xs => qaddS x (qsumS xs)

theorem rep_sum {w : V → M31} :
    ∀ (xs : List (Fin 4 → PV)) (zs : List QM31), xs.length = zs.length →
      (∀ k (h1 : k < xs.length) (h2 : k < zs.length), Rep w (xs[k]'h1) (zs[k]'h2)) →
      Rep w (qsumS xs) zs.sum
  | [], [], _, _ => by
    unfold Rep; funext i; fin_cases i <;> simp [qsumS, qzeroS, evS, limb]
  | x :: xs, z :: zs, hl, h => by
    simp only [qsumS, List.sum_cons]
    exact rep_add (h 0 (by simp) (by simp))
      (rep_sum xs zs (by simpa using hl) (fun k h1 h2 => h (k+1) (by simpa using h1) (by simpa using h2)))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem deg_sum (d : ℕ) : ∀ (xs : List (Fin 4 → PV)), (∀ x ∈ xs, Deg x d) → Deg (qsumS xs) d
  | [], _ => fun i => by simp [qsumS, qzeroS]
  | x :: xs, h => deg_add (h x (by simp)) (deg_sum d xs (fun y hy => h y (by simp [hy])))

/-! ### The challenge variables -/

/-- Symbolic `alpha i`. -/
def alphaS (i : Fin 10) : Fin 4 → PV := fun l => X (i, l)

/-- Limbs of a challenge vector. -/
def alphaLimbs (alpha : Fin 10 → QM31) : V → M31 := fun v => limb (alpha v.1) v.2

theorem rep_alpha (alpha : Fin 10 → QM31) (i : Fin 10) : Rep (alphaLimbs alpha) (alphaS i) (alpha i) := by
  unfold Rep; funext l; simp [evS, alphaS, alphaLimbs]

theorem deg_alpha (i : Fin 10) : Deg (alphaS i) 1 := fun l => by simp [alphaS, totalDegree_X]

/-! ### Kind 1: the MLE weight at the challenge point -/

def factorS (row : Fin 10 → Bool) (i : Fin 10) : Fin 4 → PV :=
  if row i then alphaS i else qsubS (qconstS 1) (alphaS i)

def kind1S (row : Fin 10 → Bool) : Fin 4 → PV := qprodS (List.ofFn (factorS row))

theorem kind1_deg (row : Fin 10 → Bool) : Deg (kind1S row) 10 := by
  have h := deg_prod 1 (List.ofFn (factorS row)) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    unfold factorS
    split
    · exact deg_alpha i
    · exact deg_sub (deg_mono (deg_const 1) (Nat.zero_le _)) (deg_alpha i))
  rw [List.length_ofFn, mul_one] at h
  exact h

theorem kind1_rep (alpha : Fin 10 → QM31) (row : Fin 10 → Bool) :
    Rep (alphaLimbs alpha) (kind1S row)
      (∏ i : Fin 10, (if row i then alpha i else 1 - alpha i)) := by
  rw [← List.prod_ofFn]
  apply rep_prod _ _ (by simp)
  intro k h1 h2
  simp only [List.getElem_ofFn]
  unfold factorS
  split
  · exact rep_alpha alpha _
  · exact rep_sub (rep_const _ 1) (rep_alpha alpha _)

/-- The MLE weight of one row at the challenge point (`mleL x` applied to the row's unit
column, which is `GuardModel.weightAt c 1 row` by the definition of `LateRows.functionals`; that
definitional identification is not replayed here, it timed out in `whnf` through the record). -/
theorem mle_single (alpha : Fin 10 → QM31) (row : Fin 10 → Bool) :
    PTOP.EarlyRows.mle (Pi.single row 1) (List.ofFn alpha) =
      ∏ i : Fin 10, (if row i then alpha i else 1 - alpha i) := by
  have hg : ∀ i : Fin 10, (List.ofFn alpha).getD i.val 0 = alpha i := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  unfold PTOP.EarlyRows.mle
  rw [Finset.sum_eq_single row]
  · simp only [Pi.single_eq_same, mul_one, hg]
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ row) h

#print axioms kind1_deg
#print axioms kind1_rep
#print axioms mle_single

/-! ### Kinds 2, 3: MLE weights at shifted points (generic in the point's symbolic coordinates) -/

/-- MLE weight of one row at any point list. -/
theorem mle_single_list (x : List QM31) (row : Fin 10 → Bool) :
    PTOP.EarlyRows.mle (Pi.single row 1) x =
      ∏ i : Fin 10, (if row i then x.getD i.val 0 else 1 - x.getD i.val 0) := by
  unfold PTOP.EarlyRows.mle
  rw [Finset.sum_eq_single row]
  · simp only [Pi.single_eq_same, mul_one]
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ row) h

def kindPtS (s : Fin 10 → Fin 4 → PV) (row : Fin 10 → Bool) : Fin 4 → PV :=
  qprodS (List.ofFn (fun i => if row i then s i else qsubS (qconstS 1) (s i)))

theorem kindPt_deg (s : Fin 10 → Fin 4 → PV) (ds : ℕ) (hs : ∀ i, Deg (s i) ds)
    (row : Fin 10 → Bool) : Deg (kindPtS s row) (10 * ds) := by
  have h := deg_prod ds (List.ofFn (fun i => if row i then s i else qsubS (qconstS 1) (s i))) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    split
    · exact hs i
    · exact deg_sub (deg_mono (deg_const 1) (Nat.zero_le _)) (hs i))
  rw [List.length_ofFn] at h
  exact h

theorem kindPt_rep (w : V → M31) (s : Fin 10 → Fin 4 → PV) (x : Fin 10 → QM31)
    (hs : ∀ i, Rep w (s i) (x i)) (row : Fin 10 → Bool) :
    Rep w (kindPtS s row) (∏ i : Fin 10, (if row i then x i else 1 - x i)) := by
  rw [← List.prod_ofFn]
  apply rep_prod _ _ (by simp)
  intro k h1 h2
  simp only [List.getElem_ofFn]
  split
  · exact hs _
  · exact rep_sub (rep_const _ 1) (hs _)

/-- Named hypothesis on the record's shift maps: every coordinate of each shifted point is the
evaluation, at the challenge limbs, of a symbolic vector of total degree <= ds. -/
def ShiftPoly (shift : Fin 2 → List QM31 → List QM31) (ds : ℕ) : Prop :=
  ∀ k : Fin 2, ∃ s : Fin 10 → Fin 4 → PV, (∀ i, Deg (s i) ds) ∧
    ∀ alpha : Fin 10 → QM31, ∀ i, Rep (alphaLimbs alpha) (s i) ((shift k (List.ofFn alpha)).getD i.val 0)

/-- Kinds 2, 3 (claim points 1, 2): polynomial of degree <= 10 * ds, under `ShiftPoly`. -/
theorem kindShift_poly (shift : Fin 2 → List QM31 → List QM31) (ds : ℕ) (h : ShiftPoly shift ds)
    (k : Fin 2) (row : Fin 10 → Bool) :
    ∃ P : Fin 4 → PV, Deg P (10 * ds) ∧ ∀ alpha : Fin 10 → QM31,
      Rep (alphaLimbs alpha) P (PTOP.EarlyRows.mle (Pi.single row 1) (shift k (List.ofFn alpha))) := by
  obtain ⟨s, hd, hr⟩ := h k
  refine ⟨kindPtS s row, kindPt_deg s ds hd row, fun alpha => ?_⟩
  rw [mle_single_list]
  exact kindPt_rep _ s _ (hr alpha) row

/-! ### Kind 4: the extra two-univariate functional -/

theorem qpow_rep (w : V → M31) (x : Fin 4 → PV) (z : QM31) (hx : Rep w x z) :
    ∀ n, Rep w (qpow x n) (z ^ n)
  | 0 => by
    unfold Rep; funext i; fin_cases i <;> simp [qpow, qone, evS, limb, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | n + 1 => by
    rw [qpow, pow_succ]
    exact rep_mul (qpow_rep w x z hx n) hx

theorem qpow_deg (x : Fin 4 → PV) (d : ℕ) (hx : Deg x d) : ∀ n, Deg (qpow x n) (n * d)
  | 0 => fun i => by fin_cases i <;> simp [qpow, qone]
  | n + 1 => by
    rw [qpow]
    refine deg_mono (deg_mul (qpow_deg x d hx n) hx) ?_
    ring_nf; omega

/-- Symbolic `∑_{i<28} (dc_i * a^i + dc_{28+i} * b^i)` at `a = alpha 8`, `b = alpha 9`. -/
def kind4S (dc : Fin 56 → QM31) : Fin 4 → PV :=
  qsumS (List.ofFn (fun i : Fin 28 =>
    qaddS (qmul (qconstS (dc ⟨i.val, by omega⟩)) (qpow (alphaS 8) i.val))
      (qmul (qconstS (dc ⟨28 + i.val, by omega⟩)) (qpow (alphaS 9) i.val))))

theorem kind4_deg (dc : Fin 56 → QM31) : Deg (kind4S dc) 27 := by
  apply deg_sum
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have hi : i.val ≤ 27 := by omega
  have h8 := deg_mono (deg_mul (deg_const (dc ⟨i.val, by omega⟩)) (qpow_deg _ 1 (deg_alpha 8) i.val))
    (by omega : 0 + i.val * 1 ≤ 27)
  have h9 := deg_mono (deg_mul (deg_const (dc ⟨28 + i.val, by omega⟩)) (qpow_deg _ 1 (deg_alpha 9) i.val))
    (by omega : 0 + i.val * 1 ≤ 27)
  exact deg_add h8 h9

theorem kind4_rep (alpha : Fin 10 → QM31) (dc : Fin 56 → QM31) :
    Rep (alphaLimbs alpha) (kind4S dc)
      (∑ i : Fin 28, (dc ⟨i.val, by omega⟩ * alpha 8 ^ i.val + dc ⟨28 + i.val, by omega⟩ * alpha 9 ^ i.val)) := by
  rw [← List.sum_ofFn]
  apply rep_sum _ _ (by simp)
  intro k h1 h2
  simp only [List.getElem_ofFn]
  exact rep_add (rep_mul (rep_const _ _) (qpow_rep _ _ _ (rep_alpha alpha 8) _))
    (rep_mul (rep_const _ _) (qpow_rep _ _ _ (rep_alpha alpha 9) _))

#print axioms mle_single_list
#print axioms kindPt_deg
#print axioms kindShift_poly
#print axioms kind4_deg
#print axioms kind4_rep
end AspisRefine.CompleteV2Guard
end
