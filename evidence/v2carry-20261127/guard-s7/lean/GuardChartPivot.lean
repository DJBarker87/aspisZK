import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs

/-! Chart lemmas for the support form of the balancing transpose (spec13).

Generic over a field `K`, a row type `R`, a column type `C`, weights `raw : R → C → K` and a finite
support `S`.  The carrier is the set of masks supported on `S` with sum zero over `S`; the chart of a
guard is the dependent row `d ∈ S` against which the other rows are shifted.  Chart independence
holds among rows of the SUPPORT; `outside_chart_counterexample` shows it fails for `d ∉ S`.
`chart_rank_free` adds free (unbalanced) rows `A`, the shape of the trace guard's active rows.
Source helper statements only; nothing here is attached to the implementation. -/
noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace PTOP.GuardChartPivot

variable {K : Type*} [Field K] {R C : Type*} [DecidableEq R]

/-- (a) Support transpose: any constant vector `c` may be subtracted from the weights. -/
theorem support_transpose (I S : Finset R) (hS : S ⊆ I) (raw : R → C → K) (m : R → K)
    (hm0 : ∀ r ∈ I, r ∉ S → m r = 0) (hsum : ∑ r ∈ S, m r = 0) (c : C → K) (k : C) :
    ∑ r ∈ I, raw r k * m r = ∑ r ∈ S, (raw r k - c k) * m r := by
  have h1 : ∑ r ∈ I, raw r k * m r = ∑ r ∈ S, raw r k * m r := by
    symm
    apply Finset.sum_subset hS
    intro r hr hrS
    rw [hm0 r hr hrS, mul_zero]
  rw [h1]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]

/-- Masks supported on `S` with sum zero over `S`. -/
def carrier (S : Finset R) : Submodule K (R → K) where
  carrier := {m | (∀ r, r ∉ S → m r = 0) ∧ ∑ r ∈ S, m r = 0}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    refine ⟨fun r hr => by simp [ha0 r hr, hb0 r hr], ?_⟩
    simp [Finset.sum_add_distrib, ha1, hb1]
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' := by
    rintro a x ⟨hx0, hx1⟩
    refine ⟨fun r hr => by simp [hx0 r hr], ?_⟩
    simp [← Finset.mul_sum, hx1]

/-- The functionals `m ↦ (k ↦ ∑_S raw r k * m r)` on the carrier. -/
def functionals (S : Finset R) (raw : R → C → K) : carrier (K := K) S →ₗ[K] (C → K) where
  toFun m := fun k => ∑ r ∈ S, raw r k * m.1 r
  map_add' x y := by
    funext k
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext k
    simp [Finset.mul_sum, mul_left_comm]

/-- Shifted matrix over the rows `T`: entry `(k, r) = raw r k - raw d k`. -/
def shiftMatrix (raw : R → C → K) (T : Finset R) (d : R) : Matrix C T K :=
  fun k r => raw r.1 k - raw d k

/-- The chart matrix at `d`: rows `S \ {d}`. -/
def chartMatrix (raw : R → C → K) (S : Finset R) (d : R) : Matrix C (S.erase d : Finset R) K :=
  shiftMatrix raw (S.erase d) d

theorem functional_eq_chart (S : Finset R) (d : R) (hd : d ∈ S) (raw : R → C → K) (m : R → K)
    (hm : m ∈ carrier (K := K) S) [Fintype C] :
    (fun k => ∑ r ∈ S, raw r k * m r) =
      (chartMatrix raw S d).mulVecLin (fun r => m r.1) := by
  funext k
  have h := support_transpose S S (Finset.Subset.refl _) raw m (fun r _ hr => hm.1 r hr) hm.2
    (fun k => raw d k) k
  rw [h]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, chartMatrix, shiftMatrix]
  rw [Finset.sum_coe_sort (S.erase d) (fun r => (raw r k - raw d k) * m r)]
  exact (Finset.sum_erase S (f := fun r => (raw r k - raw d k) * m r) (by simp)).symm

/-- (b) The functionals' range equals the chart matrix's range, for every `d ∈ S`. -/
theorem chart_range [Fintype C] (S : Finset R) (d : R) (hd : d ∈ S) (raw : R → C → K) :
    LinearMap.range (functionals S raw) = LinearMap.range (chartMatrix raw S d).mulVecLin := by
  ext y
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨fun r => m.1 r.1, (functional_eq_chart S d hd raw m.1 m.2).symm⟩
  · rintro ⟨v, rfl⟩
    classical
    let m : R → K := fun r =>
      if h : r ∈ S.erase d then v ⟨r, h⟩ else if r = d then -∑ s, v s else 0
    have hmE : ∀ s : (S.erase d : Finset R), m s.1 = v s := fun s => by
      change (if h : s.1 ∈ S.erase d then v ⟨s.1, h⟩ else
        if s.1 = d then -∑ s, v s else 0) = v s
      rw [dif_pos s.2]
    have hsumE : ∑ r ∈ S.erase d, m r = ∑ s, v s := by
      rw [← Finset.sum_coe_sort (S.erase d) m]
      exact Finset.sum_congr rfl (fun s _ => hmE s)
    have hmd : m d = -∑ s, v s := by
      change (if h : d ∈ S.erase d then v ⟨d, h⟩ else
        if d = d then -∑ s, v s else 0) = _
      rw [dif_neg (Finset.notMem_erase d S), if_pos rfl]
    have hmem : m ∈ carrier (K := K) S := by
      refine ⟨fun r hr => ?_, ?_⟩
      · have h1 : r ∉ S.erase d := fun h => hr (Finset.mem_of_mem_erase h)
        have h2 : r ≠ d := fun h => hr (h ▸ hd)
        change (if h : r ∈ S.erase d then v ⟨r, h⟩ else
          if r = d then -∑ s, v s else 0) = 0
        rw [dif_neg h1, if_neg h2]
      · rw [← Finset.add_sum_erase S m hd, hmd, hsumE]; ring
    refine ⟨⟨m, hmem⟩, ?_⟩
    have := functional_eq_chart S d hd raw m hmem
    change (fun k => ∑ r ∈ S, raw r k * m r) = _
    rw [this]
    congr 1
    funext s
    exact hmE s

/-- (b) `chart_rank`: the carrier's functionals have the rank of the chart matrix. -/
theorem chart_rank [Fintype C] (S : Finset R) (d : R) (hd : d ∈ S) (raw : R → C → K) :
    Module.finrank K (LinearMap.range (functionals S raw)) = (chartMatrix raw S d).rank := by
  rw [chart_range S d hd raw]
  rfl

/-- (b) Surjectivity onto the whole column space iff the chart matrix has full rank
`card C` (for `C = Fin n`: `n` independent columns). -/
theorem chart_surjective_iff [Fintype C] (S : Finset R) (d : R) (hd : d ∈ S) (raw : R → C → K) :
    Function.Surjective (functionals S raw) ↔ (chartMatrix raw S d).rank = Fintype.card C := by
  rw [← chart_rank S d hd raw, ← LinearMap.range_eq_top]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h]
    simp

/-- (c) Chart change: for `d`, `e` both in the support the two chart matrices have equal rank. -/
theorem chart_change [Fintype C] (S : Finset R) (d e : R) (hd : d ∈ S) (he : e ∈ S)
    (raw : R → C → K) : (chartMatrix raw S d).rank = (chartMatrix raw S e).rank := by
  rw [← chart_rank S d hd raw, ← chart_rank S e he raw]

/-- First `n` functionals of a wider column family (the guard's `n = 112` and `n = 16`). -/
theorem chart_rank_prefix {N : ℕ} (n : ℕ) (h : n ≤ N) (S : Finset R) (d : R) (hd : d ∈ S)
    (raw : R → Fin N → K) :
    Module.finrank K (LinearMap.range (functionals S (fun r (k : Fin n) => raw r (Fin.castLE h k))))
      = (chartMatrix (fun r (k : Fin n) => raw r (Fin.castLE h k)) S d).rank :=
  chart_rank S d hd _

/-! (d) A chart outside the support is unsound. -/
section Counterexample

/-- Rows `0,1,2`, one column; weights `1,1,0`. -/
def toyRaw : Fin 3 → Fin 1 → ℚ := fun r _ => if r = 2 then 0 else 1

def toyS : Finset (Fin 3) := {0, 1}

theorem toy_functionals_zero : functionals (K := ℚ) toyS toyRaw = 0 := by
  ext m k
  have h : ∑ r ∈ toyS, toyRaw r k * m.1 r = ∑ r ∈ toyS, m.1 r := by
    apply Finset.sum_congr rfl
    intro r hr
    have : r ≠ 2 := by
      intro h; subst h; simp [toyS] at hr
    simp [toyRaw, this]
  change ∑ r ∈ toyS, toyRaw r k * m.1 r = 0
  rw [h]; exact m.2.2

theorem toy_carrier_rank : Module.finrank ℚ (LinearMap.range (functionals (K := ℚ) toyS toyRaw)) = 0 := by
  rw [toy_functionals_zero]; simp

theorem toy_shift_rank : (shiftMatrix toyRaw toyS 2).rank = 1 := by
  apply le_antisymm
  · have h := Submodule.finrank_le (LinearMap.range (shiftMatrix toyRaw toyS 2).mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h
  · have hmem0 : (0 : Fin 3) ∈ toyS := Finset.mem_insert_self 0 {1}
    have h1 : (shiftMatrix toyRaw toyS 2).mulVecLin (Pi.single ⟨0, hmem0⟩ 1) 0 = 1 := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      change toyRaw 0 0 - toyRaw 2 0 = 1
      simp [toyRaw]
    have hne : LinearMap.range (shiftMatrix toyRaw toyS 2).mulVecLin ≠ ⊥ := by
      intro hb
      have h0 : (shiftMatrix toyRaw toyS 2).mulVecLin (Pi.single ⟨0, hmem0⟩ 1) ∈
          LinearMap.range (shiftMatrix toyRaw toyS 2).mulVecLin := ⟨_, rfl⟩
      rw [hb, Submodule.mem_bot] at h0
      rw [h0] at h1
      simp at h1
    exact Submodule.one_le_finrank_iff.mpr hne

/-- (d) With `d = 2 ∉ S = {0,1}` the matrix `(raw r k - raw d k)` over ALL of `S` has rank `1`,
the carrier's functionals have rank `0` (so are not onto the one column), yet the shifted matrix
would pass a rank-`1` test: a guard using a chart outside the support is unsound. -/
theorem outside_chart_counterexample :
    (2 : Fin 3) ∉ toyS ∧
    Module.finrank ℚ (LinearMap.range (functionals (K := ℚ) toyS toyRaw)) = 0 ∧
    (shiftMatrix toyRaw toyS 2).rank = 1 ∧
    ¬ Function.Surjective (functionals (K := ℚ) toyS toyRaw) := by
  refine ⟨by simp [toyS], toy_carrier_rank, toy_shift_rank, ?_⟩
  intro hs
  have h := LinearMap.range_eq_top.mpr hs
  have h2 := toy_carrier_rank
  rw [h] at h2
  simp at h2

end Counterexample

end PTOP.GuardChartPivot
#print axioms PTOP.GuardChartPivot.support_transpose
#print axioms PTOP.GuardChartPivot.chart_rank
#print axioms PTOP.GuardChartPivot.chart_surjective_iff
#print axioms PTOP.GuardChartPivot.chart_change
#print axioms PTOP.GuardChartPivot.outside_chart_counterexample
