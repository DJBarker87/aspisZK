import GuardChartPivot

/-! Free rows (spec13): the trace guard's active rows enter the column unshifted.

`traceColumn` (TraceReads on codex/pv-link-tr-20261118) is `raw r - raw 1023` on rows of the
balanced set and `raw r` on active rows.  With support `S` (balanced, dependent row `d`) and free
rows `A` disjoint from `S`, the carrier is the masks on `S ∪ A` with sum zero over `S` only, and its
functionals have the rank of the matrix whose columns are the shifted `S ∖ {d}` rows and the
unshifted `A` rows.  Source helper statements only. -/
noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace PTOP.GuardChartPivot

variable {K : Type*} [Field K] {R C : Type*} [DecidableEq R] [Fintype C]

/-- Masks supported on `S ∪ A` with sum zero over `S` only. -/
def carrierF (S A : Finset R) : Submodule K (R → K) where
  carrier := {m | (∀ r, r ∉ S → r ∉ A → m r = 0) ∧ ∑ r ∈ S, m r = 0}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    refine ⟨fun r h1 h2 => by simp [ha0 r h1 h2, hb0 r h1 h2], ?_⟩
    simp [Finset.sum_add_distrib, ha1, hb1]
  zero_mem' := ⟨fun _ _ _ => rfl, by simp⟩
  smul_mem' := by
    rintro a x ⟨hx0, hx1⟩
    refine ⟨fun r h1 h2 => by simp [hx0 r h1 h2], ?_⟩
    simp [← Finset.mul_sum, hx1]

def functionalsF (S A : Finset R) (raw : R → C → K) : carrierF (K := K) S A →ₗ[K] (C → K) where
  toFun m := fun k => ∑ r ∈ S ∪ A, raw r k * m.1 r
  map_add' x y := by
    funext k
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext k
    simp [Finset.mul_sum, mul_left_comm]

/-- Rows of `S ∖ {d}` shifted by `raw d`, rows of `A` unshifted. -/
def chartMatrixF (raw : R → C → K) (S A : Finset R) (d : R) :
    Matrix C ((S.erase d : Finset R) ⊕ (A : Finset R)) K :=
  fun k x => Sum.elim (fun r => raw r.1 k - raw d k) (fun a => raw a.1 k) x

theorem functionalF_eq_chart (S A : Finset R) (hdisj : Disjoint S A) (d : R) (hd : d ∈ S)
    (raw : R → C → K) (m : R → K) (hm : m ∈ carrierF (K := K) S A) :
    (fun k => ∑ r ∈ S ∪ A, raw r k * m r) =
      (chartMatrixF raw S A d).mulVecLin
        (Sum.elim (fun r : ↥(S.erase d) => m r.1) (fun a : ↥A => m a.1)) := by
  funext k
  have h := support_transpose S S (Finset.Subset.refl _) raw m
    (fun r hr hrn => absurd hr hrn) hm.2 (fun k => raw d k) k
  rw [Finset.sum_union hdisj, h]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, chartMatrixF,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_coe_sort (S.erase d) (fun r => (raw r k - raw d k) * m r),
    Finset.sum_coe_sort A (fun r => raw r k * m r)]
  rw [Finset.sum_erase S (f := fun r => (raw r k - raw d k) * m r) (by simp)]

theorem chartF_range (S A : Finset R) (hdisj : Disjoint S A) (d : R) (hd : d ∈ S)
    (raw : R → C → K) :
    LinearMap.range (functionalsF S A raw) = LinearMap.range (chartMatrixF raw S A d).mulVecLin := by
  ext y
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨_, (functionalF_eq_chart S A hdisj d hd raw m.1 m.2).symm⟩
  · rintro ⟨v, rfl⟩
    classical
    let vT : ↥(S.erase d) → K := fun s => v (Sum.inl s)
    let vA : ↥A → K := fun a => v (Sum.inr a)
    let m : R → K := fun r =>
      if h : r ∈ S.erase d then vT ⟨r, h⟩ else
        if r = d then -∑ s, vT s else
          if h : r ∈ A then vA ⟨r, h⟩ else 0
    have hmE : ∀ s : ↥(S.erase d), m s.1 = vT s := fun s => by
      change (if h : s.1 ∈ S.erase d then vT ⟨s.1, h⟩ else _) = vT s
      rw [dif_pos s.2]
    have hmA : ∀ a : ↥A, m a.1 = vA a := fun a => by
      have hnS : a.1 ∉ S := fun h => Finset.disjoint_left.mp hdisj h a.2
      have h1 : a.1 ∉ S.erase d := fun h => hnS (Finset.mem_of_mem_erase h)
      have h2 : a.1 ≠ d := fun h => hnS (h ▸ hd)
      change (if h : a.1 ∈ S.erase d then vT ⟨a.1, h⟩ else
        if a.1 = d then -∑ s, vT s else if h : a.1 ∈ A then vA ⟨a.1, h⟩ else 0) = vA a
      rw [dif_neg h1, if_neg h2, dif_pos a.2]
    have hsumE : ∑ r ∈ S.erase d, m r = ∑ s, vT s := by
      rw [← Finset.sum_coe_sort (S.erase d) m]
      exact Finset.sum_congr rfl (fun s _ => hmE s)
    have hmd : m d = -∑ s, vT s := by
      change (if h : d ∈ S.erase d then vT ⟨d, h⟩ else
        if d = d then -∑ s, vT s else if h : d ∈ A then vA ⟨d, h⟩ else 0) = _
      rw [dif_neg (Finset.notMem_erase d S), if_pos rfl]
    have hmem : m ∈ carrierF (K := K) S A := by
      refine ⟨fun r hrS hrA => ?_, ?_⟩
      · have h1 : r ∉ S.erase d := fun h => hrS (Finset.mem_of_mem_erase h)
        have h2 : r ≠ d := fun h => hrS (h ▸ hd)
        change (if h : r ∈ S.erase d then vT ⟨r, h⟩ else
          if r = d then -∑ s, vT s else if h : r ∈ A then vA ⟨r, h⟩ else 0) = 0
        rw [dif_neg h1, if_neg h2, dif_neg hrA]
      · rw [← Finset.add_sum_erase S m hd, hmd, hsumE]; ring
    refine ⟨⟨m, hmem⟩, ?_⟩
    have := functionalF_eq_chart S A hdisj d hd raw m hmem
    change (fun k => ∑ r ∈ S ∪ A, raw r k * m r) = _
    rw [this]
    congr 1
    funext x
    cases x with
    | inl s => exact hmE s
    | inr a => exact hmA a

/-- Rank of the carrier's functionals with free rows `A`. -/
theorem chart_rank_free (S A : Finset R) (hdisj : Disjoint S A) (d : R) (hd : d ∈ S)
    (raw : R → C → K) :
    Module.finrank K (LinearMap.range (functionalsF S A raw)) = (chartMatrixF raw S A d).rank := by
  rw [chartF_range S A hdisj d hd raw]
  rfl

theorem chart_change_free (S A : Finset R) (hdisj : Disjoint S A) (d e : R) (hd : d ∈ S)
    (he : e ∈ S) (raw : R → C → K) :
    (chartMatrixF raw S A d).rank = (chartMatrixF raw S A e).rank := by
  rw [← chart_rank_free S A hdisj d hd raw, ← chart_rank_free S A hdisj e he raw]

theorem chart_surjective_iff_free (S A : Finset R) (hdisj : Disjoint S A) (d : R) (hd : d ∈ S)
    (raw : R → C → K) :
    Function.Surjective (functionalsF S A raw) ↔
      (chartMatrixF raw S A d).rank = Fintype.card C := by
  rw [← chart_rank_free S A hdisj d hd raw, ← LinearMap.range_eq_top]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h]
    simp

end PTOP.GuardChartPivot
#print axioms PTOP.GuardChartPivot.chart_rank_free
#print axioms PTOP.GuardChartPivot.chart_change_free
#print axioms PTOP.GuardChartPivot.chart_surjective_iff_free
