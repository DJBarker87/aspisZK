import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import GuardModelWide

/-! COMPLETENESS row 15, guard refusals (30 November 2026): the rank-deficiency /
Schwartz-Zippel method for `epsT` (traceGuard), `epsG` (guard4) and `epsE` (extraMask9) of
`AspisRefine.CompleteV2Quick.quick_exhaust_bound`. Status: target not yet established.

Each guard accepts on rank conditions of explicit matrices whose entries depend on the
challenges (`GuardModel.covered`, `EndLink.G4a..G4e`; `searchColumns` rank is linear rank by
`searchColumns_rank_eq`). For one such condition "rank = n" on an m x n matrix whose entries are
polynomials of total degree <= D in k challenge coordinates:
* `rank_lt_det_zero`: rank < n forces every n x n row minor to vanish;
* `det_eval`, `totalDegree_det_le`: a minor of the evaluated matrix is the evaluation of one
  polynomial of total degree <= n * D;
* `minor_zero_fraction`: if that polynomial is nonzero (a single witness point with the minor
  nonzero suffices, `det_ne_zero_of_witness`), the fraction of coordinate vectors in S^k where the
  rank condition fails is at most n * D / |S| (Mathlib `schwartz_zippel_totalDegree`).
The concrete guard instances need, per condition: the entries written as polynomials in the M31
coordinates of the challenges with a degree bound, and a witness point with a nonzero minor.

Closed here: guard4's G4c (`EndLink.G4c`, model `gamma27 = pair (gamma^27)`,
`gamma28 = pair (gamma^28)`) EXACTLY, without Schwartz-Zippel: the 2x2 determinant is
`gamma.im * norm (gamma)^27` (`g4c_det`), so G4c fails iff `gamma ∈ QM31`
(`g4c_fail_iff`), a set of P^4 of the P^8 wide values (`g4c_fail_card`): mass P^-4 = about
2^-124 for uniform gamma. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AspisRefine.CompleteV2Guard
open MvPolynomial Finset
attribute [local instance] Classical.propDecidable

section Generic
variable {F : Type} [Field F]

/-- Total degree of a determinant of polynomial entries of degree <= D. -/
theorem totalDegree_det_le {σ : Type} {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ F))
    (D : ℕ) (h : ∀ i j, (M i j).totalDegree ≤ D) : M.det.totalDegree ≤ n * D := by
  rw [Matrix.det_apply]
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial σ F),
      (∀ i, (f i).totalDegree ≤ D) → (∏ i ∈ s, f i).totalDegree ≤ s.card * D := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      calc (f a * ∏ i ∈ s, f i).totalDegree ≤ (f a).totalDegree + (∏ i ∈ s, f i).totalDegree :=
            totalDegree_mul _ _
        _ ≤ D + s.card * D := Nat.add_le_add (hf a) ih
        _ = (s.card + 1) * D := by ring
  have hsum : ∀ (s : Finset (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n) → MvPolynomial σ F),
      (∀ p, (g p).totalDegree ≤ n * D) → (∑ p ∈ s, g p).totalDegree ≤ n * D := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (totalDegree_add _ _).trans (max_le (hg a) ih)
  apply hsum
  intro p
  have hp : (∏ i, M (p i) i).totalDegree ≤ n * D := by
    have := hprod Finset.univ (fun i => M (p i) i) (fun i => h _ _)
    simpa using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, totalDegree_neg]; exact hp

/-- A minor of the evaluated matrix is the evaluation of the polynomial minor. -/
theorem det_eval {σ : Type} {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ F)) (x : σ → F) :
    eval x M.det = (M.map (eval x)).det :=
  RingHom.map_det (eval x) M

/-- Rank deficiency forces every square row minor to vanish. -/
theorem rank_lt_det_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (rows : Fin n → Fin m)
    (h : A.rank < n) : (A.submatrix rows id).det = 0 := by
  by_contra hd
  have hu : IsUnit (A.submatrix rows id) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hr := Matrix.rank_of_isUnit _ hu
  have hle := Matrix.rank_submatrix_le A rows id
  rw [hr, Fintype.card_fin] at hle
  omega

/-- A witness point with a nonzero minor makes the polynomial minor nonzero. -/
theorem det_ne_zero_of_witness {σ : Type} {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ F))
    (x : σ → F) (hx : (M.map (eval x)).det ≠ 0) : M.det ≠ 0 := by
  intro h0
  apply hx
  rw [← det_eval, h0, map_zero]

/-- Schwartz-Zippel for one minor: the fraction of coordinate vectors in S^k at which the
minor vanishes is at most n * D / |S|. -/
theorem minor_zero_fraction {k n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) F))
    (D : ℕ) (hdeg : ∀ i j, (M i j).totalDegree ≤ D) (hne : M.det ≠ 0) (S : Finset F) :
    (#{x ∈ Fintype.piFinset (fun _ => S) | (M.map (eval x)).det = 0} : NNRat) / (#S ^ k : NNRat) ≤
      (n * D : NNRat) / #S := by
  have hsz := schwartz_zippel_totalDegree hne S
  refine le_trans ?_ (hsz.trans ?_)
  · gcongr with x
    exact det_eval M x
  · gcongr
    exact_mod_cast totalDegree_det_le M D hdeg

/-- Set form of `minor_zero_fraction` (no decidability instance in the statement): any set of
coordinate vectors in S^k on which the minor vanishes has at most an n * D / |S| fraction. -/
theorem minor_zero_set {k n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) F))
    (D : ℕ) (hdeg : ∀ i j, (M i j).totalDegree ≤ D) (hne : M.det ≠ 0) (S : Finset F)
    (T : Finset (Fin k → F)) (hTS : T ⊆ Fintype.piFinset (fun _ => S))
    (hT : ∀ x ∈ T, (M.map (eval x)).det = 0) :
    (#T : NNRat) / (#S ^ k : NNRat) ≤ (n * D : NNRat) / #S := by
  refine le_trans ?_ (minor_zero_fraction M D hdeg hne S)
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨hTS hx, hT x hx⟩

/-- The rank-failure set of a polynomial matrix is inside the zero set of any chosen minor. -/
theorem rank_fail_fraction {k m n : ℕ} (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin k) F))
    (rows : Fin n → Fin m) (D : ℕ) (hdeg : ∀ i j, (A i j).totalDegree ≤ D)
    (witness : Fin k → F)
    (hw : ((A.submatrix rows id).map (eval witness)).det ≠ 0) (S : Finset F) :
    (#{x ∈ Fintype.piFinset (fun _ => S) | (A.map (eval x)).rank < n} : NNRat) / (#S ^ k : NNRat) ≤
      (n * D : NNRat) / #S := by
  have hne := det_ne_zero_of_witness _ witness hw
  refine le_trans ?_ (minor_zero_fraction (A.submatrix rows id) D (fun i j => hdeg _ _) hne S)
  gcongr with y _
  intro hr
  rw [← Matrix.submatrix_map]
  exact rank_lt_det_zero (A.map (eval y)) rows hr

#print axioms totalDegree_det_le
#print axioms det_eval
#print axioms rank_lt_det_zero
#print axioms det_ne_zero_of_witness
#print axioms minor_zero_fraction
#print axioms minor_zero_set
#print axioms rank_fail_fraction
end Generic

section G4c
open FieldInstance54

instance wideFact : Fact (∀ r : QM31, r ^ 2 ≠ wideU + 0 * r) := inferInstance

/-- The G4c determinant of `(pair (gamma^27), pair (gamma^28))`. -/
theorem g4c_det (g : WideE) :
    (g ^ 27).re * (g ^ 28).im - (g ^ 27).im * (g ^ 28).re = g.im * QuadraticAlgebra.norm (g ^ 27) := by
  rw [pow_succ g 27]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.norm_def]
  ring

/-- G4c fails exactly when gamma lies in QM31 (`GuardModel.InQM31`). -/
theorem g4c_fail_iff (g : WideE) :
    (g ^ 27).re * (g ^ 28).im - (g ^ 27).im * (g ^ 28).re = 0 ↔ PTOP.GuardModel.InQM31 g := by
  rw [g4c_det, PTOP.GuardModel.InQM31]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · have hz : g ^ 27 = 0 := QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h
      have : g = 0 := pow_eq_zero_iff (by norm_num) |>.mp hz
      rw [this]; rfl
  · intro h; rw [h, zero_mul]

/-- The failure set has P^4 elements among the P^8 wide values. -/
theorem g4c_fail_card :
    (Finset.univ.filter (fun g : WideE => PTOP.GuardModel.InQM31 g)).card = P ^ 4 := by
  classical
  have e : {g : WideE // PTOP.GuardModel.InQM31 g} ≃ QM31 :=
    { toFun := fun g => g.1.re
      invFun := fun x => ⟨⟨x, 0⟩, rfl⟩
      left_inv := by
        rintro ⟨g, hg⟩
        apply Subtype.ext
        apply QuadraticAlgebra.ext
        · rfl
        · exact hg.symm
      right_inv := fun _ => rfl }
  rw [← qm31_card, ← Fintype.card_congr e, Fintype.card_subtype]

#print axioms g4c_det
#print axioms g4c_fail_iff
#print axioms g4c_fail_card
end G4c
end AspisRefine.CompleteV2Guard
end
