import EndLinkPivot
import GuardChartPivot
import GuardChartPivotFree
import TraceLinkP

/-! Tie of the chart lemmas to the specification's guards (spec13).

(2) `G4aAt pivotRow`'s rank clause is the rank of the carrier's functionals on
`paddingSupport = {pivotRow} ∪ paddingRows` once three NAMED attachment hypotheses hold:
`PaddingEntriesAreChart` (the matrix `g.padding` is the shifted weights `raw r - raw pivotRow`),
`PaddingRowsInjective` (the 94 scheduled rows are distinct) and `SearchRankIsLinearRank`
(the abstract elimination `searchColumns` returns the linear-algebra rank; NOT proved here, and not
proved anywhere in `EndLink`).  The two mask-side obligations `H1PaddingSupport` and
`H1PaddingDependent` are named predicates for the linking lane.
(3) The trace guard in the chart of row 1023 is stated as an instance of the free-row chart lemma.
Source helper statements only; no implementation fact is asserted. -/
noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace PTOP.GuardChartPivot
open PTOP.EndLink (GuardMatrices searchColumns)
open PTOP.EndLinkPivot (G4aAt)

section G4a
variable {f K E : Type*} [Field f] [Field K] [Field E]

/-- Attachment hypothesis: the guard's padding matrix is the chart matrix of weights `raw`
at the pivot row (column `j` = `raw (paddingRows j) - raw pivotRow`). -/
def PaddingEntriesAreChart (g : GuardMatrices f K E) (pivotRow : Fin 1024)
    (raw : Fin 1024 → Fin 94 → K) : Prop :=
  ∀ j k, g.padding j k = raw (g.paddingRows j) k - raw pivotRow k

/-- Attachment hypothesis: the 94 scheduled rows are distinct (the code's literal PADDING list). -/
def PaddingRowsInjective (g : GuardMatrices f K E) : Prop := Function.Injective g.paddingRows

/-- Attachment hypothesis: the abstract elimination's rank is the linear rank of its columns. -/
def SearchRankIsLinearRank (g : GuardMatrices f K E) : Prop :=
  (searchColumns (List.ofFn g.padding)).rank =
    (Matrix.of fun (k : Fin 94) (j : Fin 94) => g.padding j k).rank

/-- Support `PADDING ∪ {pivotRow}` (for the code's G4a: `pivotRow = 0`). -/
def paddingSupport (g : GuardMatrices f K E) (pivotRow : Fin 1024) : Finset (Fin 1024) :=
  insert pivotRow (Finset.univ.image g.paddingRows)

theorem pivot_mem_support (g : GuardMatrices f K E) (pivotRow : Fin 1024) :
    pivotRow ∈ paddingSupport g pivotRow := Finset.mem_insert_self _ _

/-- The padding matrix has the linear rank of the carrier's functionals. -/
theorem padding_rank_eq_carrier_rank (g : GuardMatrices f K E) (pivotRow : Fin 1024)
    (raw : Fin 1024 → Fin 94 → K) (hne : ∀ j, g.paddingRows j ≠ pivotRow)
    (hE : PaddingEntriesAreChart g pivotRow raw) (hI : PaddingRowsInjective g) :
    (Matrix.of fun (k : Fin 94) (j : Fin 94) => g.padding j k).rank =
      Module.finrank K (LinearMap.range (functionals (paddingSupport g pivotRow) raw)) := by
  classical
  have hmem : ∀ j, g.paddingRows j ∈ (paddingSupport g pivotRow).erase pivotRow := fun j =>
    Finset.mem_erase.mpr ⟨hne j,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  have hbij : Function.Bijective (fun j => (⟨g.paddingRows j, hmem j⟩ :
      ↥((paddingSupport g pivotRow).erase pivotRow))) := by
    constructor
    · intro a b h
      exact hI (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨hx1, hx2⟩ := Finset.mem_erase.mp hx
      rcases Finset.mem_insert.mp hx2 with h | h
      · exact absurd h hx1
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
        exact ⟨j, Subtype.ext hj⟩
  let e := Equiv.ofBijective _ hbij
  have hmat : (Matrix.of fun (k : Fin 94) (j : Fin 94) => g.padding j k) =
      (chartMatrix raw (paddingSupport g pivotRow) pivotRow).submatrix (Equiv.refl (Fin 94)) e := by
    ext k j
    simp [chartMatrix, shiftMatrix, e, hE j k]
  rw [hmat, Matrix.rank_submatrix _ (Equiv.refl (Fin 94)) e,
    ← chart_rank _ pivotRow (pivot_mem_support g pivotRow) raw]

/-- (2) `G4aAt pivotRow` is: the 94 rows are inactive and not the pivot, and the carrier's
functionals on `paddingSupport` have rank 94. -/
theorem G4aAt_iff_carrier_rank (g : GuardMatrices f K E) (pivotRow : Fin 1024)
    (raw : Fin 1024 → Fin 94 → K) (hE : PaddingEntriesAreChart g pivotRow raw)
    (hI : PaddingRowsInjective g) (hS : SearchRankIsLinearRank g) :
    G4aAt pivotRow g ↔
      ((∀ j, g.paddingRows j ≠ pivotRow ∧ g.inactive (g.paddingRows j) = true) ∧
        Module.finrank K (LinearMap.range (functionals (paddingSupport g pivotRow) raw)) = 94) := by
  unfold G4aAt
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [← padding_rank_eq_carrier_rank g pivotRow raw (fun j => (h1 j).1) hE hI, ← hS]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [hS, padding_rank_eq_carrier_rank g pivotRow raw (fun j => (h1 j).1) hE hI]
    exact h2

/-- Rank 94 is surjectivity of the carrier's functionals onto the 94 columns. -/
theorem G4aAt_iff_carrier_surjective (g : GuardMatrices f K E) (pivotRow : Fin 1024)
    (raw : Fin 1024 → Fin 94 → K) (hE : PaddingEntriesAreChart g pivotRow raw)
    (hI : PaddingRowsInjective g) (hS : SearchRankIsLinearRank g) :
    G4aAt pivotRow g ↔
      ((∀ j, g.paddingRows j ≠ pivotRow ∧ g.inactive (g.paddingRows j) = true) ∧
        Function.Surjective (functionals (paddingSupport g pivotRow) raw)) := by
  rw [G4aAt_iff_carrier_rank g pivotRow raw hE hI hS]
  refine and_congr_right fun h1 => ?_
  rw [chart_surjective_iff _ pivotRow (pivot_mem_support g pivotRow) raw,
    ← chart_rank _ pivotRow (pivot_mem_support g pivotRow) raw]
  simp
end G4a

section MaskSide
variable {K : Type*} [Field K] {R : Type*} [DecidableEq R]

/-- Obligation for the linking lane: the h1_padding mask is zero on `I` outside `S`
(`S = paddingRows ∪ {0}`). -/
def H1PaddingSupport (I S : Finset R) (m : R → K) : Prop := ∀ r ∈ I, r ∉ S → m r = 0

/-- Obligation for the linking lane: its balancing cell `d` (row 0) is minus the sum of the
other cells of `S`. -/
def H1PaddingDependent (S : Finset R) (d : R) (m : R → K) : Prop := m d = -∑ r ∈ S.erase d, m r

/-- The two obligations give the chart form of the read for ANY `d ∈ S`. -/
theorem h1_padding_read (I S : Finset R) (hS : S ⊆ I) (d : R) (hd : d ∈ S) {C : Type*}
    (raw : R → C → K) (m : R → K) (hsup : H1PaddingSupport I S m)
    (hdep : H1PaddingDependent S d m) (k : C) :
    ∑ r ∈ I, raw r k * m r = ∑ r ∈ S.erase d, (raw r k - raw d k) * m r := by
  have hsum : ∑ r ∈ S, m r = 0 := by
    rw [← Finset.add_sum_erase S m hd, hdep]; ring
  rw [support_transpose I S hS raw m hsup hsum (fun k => raw d k) k]
  exact (Finset.sum_erase S (f := fun r => (raw r k - raw d k) * m r) (by simp)).symm

/-- Membership in the carrier, given zero off `I`. -/
theorem h1_padding_mem_carrier (I S : Finset R) (hS : S ⊆ I) (d : R) (hd : d ∈ S) (m : R → K)
    (hzero : ∀ r, r ∉ I → m r = 0) (hsup : H1PaddingSupport I S m)
    (hdep : H1PaddingDependent S d m) : m ∈ carrier (K := K) S := by
  refine ⟨fun r hr => ?_, ?_⟩
  · by_cases hI : r ∈ I
    · exact hsup r hI hr
    · exact hzero r hI
  · rw [← Finset.add_sum_erase S m hd, hdep]; ring
end MaskSide

section TraceGuard
variable {K : Type*} [Field K] {R : Type*} [DecidableEq R]

/-- Trace guard in chart `d` (code: `d` = row 1023): balanced rows `S` (inactive rows including the
dependent `d`), free rows `A` (active rows), first `n` of `N` coordinates.  The columns of the
guard matrix are exactly `chartMatrixF` with `C = Fin n`. -/
theorem trace_guard_rank {N : ℕ} (n : ℕ) (h : n ≤ N) (S A : Finset R) (hdisj : Disjoint S A)
    (d : R) (hd : d ∈ S) (raw : R → Fin N → K) :
    Module.finrank K (LinearMap.range
        (functionalsF S A (fun r (k : Fin n) => raw r (Fin.castLE h k)))) =
      (chartMatrixF (fun r (k : Fin n) => raw r (Fin.castLE h k)) S A d).rank :=
  chart_rank_free S A hdisj d hd _

/-- The guard's rank does not depend on which row of the balanced set is the dependent. -/
theorem trace_guard_chart_change {N : ℕ} (n : ℕ) (h : n ≤ N) (S A : Finset R)
    (hdisj : Disjoint S A) (d e : R) (hd : d ∈ S) (he : e ∈ S) (raw : R → Fin N → K) :
    (chartMatrixF (fun r (k : Fin n) => raw r (Fin.castLE h k)) S A d).rank =
      (chartMatrixF (fun r (k : Fin n) => raw r (Fin.castLE h k)) S A e).rank :=
  chart_change_free S A hdisj d e hd he _

/-- Stage-5 eligibility shape, with the three partial-bit exclusions.
As in the historical generic helper, this predicate is extended to Nat indices;
eligibleCopy_agrees_stage5 identifies it on the code's bounded carrier. -/
def eligibleCopy (r l : ℕ) : Prop :=
  ¬ ((r = 1014 ∧ 3 ≤ l ∧ l < 13) ∨ (r = 1015 ∧ 2 ≤ l ∧ l < 16) ∨
     (r = 1018 ∧ 10 ≤ l ∧ l < 16)) ∧
  (if r < 912 then 13 ≤ r % 16
  else if r < 1008 then r % 4 = 0 ∨ r % 4 = 3 ∨ (r % 4 = 1 ∧ 8 < l)
  else let t := r-1008
       ¬ (((t<6 ∨ t=8 ∨ t=12 ∨ t=14) ∧ l≤10) ∨
          (t=6 ∧ l<3) ∨ (t=7 ∧ l<2) ∨ (t=9 ∧ l≤10) ∨ (t=10 ∧ l<10)))

theorem eligibleCopy_agrees_stage5 (r l : ℕ) (hr : r < 1024) (hl : l < 16) :
    eligibleCopy r l ↔ PTOP.TraceLinkP.eligible r l := by
  simp only [eligibleCopy, PTOP.TraceLinkP.eligible, hr, hl, true_and]

theorem eligibleCopy_1023 (l : ℕ) : eligibleCopy 1023 l := by
  simp [eligibleCopy]

end TraceGuard
end PTOP.GuardChartPivot
#print axioms PTOP.GuardChartPivot.padding_rank_eq_carrier_rank
#print axioms PTOP.GuardChartPivot.G4aAt_iff_carrier_rank
#print axioms PTOP.GuardChartPivot.G4aAt_iff_carrier_surjective
#print axioms PTOP.GuardChartPivot.h1_padding_read
#print axioms PTOP.GuardChartPivot.h1_padding_mem_carrier
#print axioms PTOP.GuardChartPivot.trace_guard_rank
#print axioms PTOP.GuardChartPivot.trace_guard_chart_change
#print axioms PTOP.GuardChartPivot.eligibleCopy_1023
#print axioms PTOP.GuardChartPivot.eligibleCopy_agrees_stage5
