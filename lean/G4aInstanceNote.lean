import SearchRankIsLinearRank

/-! Correcting note on the instance of `G4aAt` (spec14).

The doc comment of `PTOP.EndLinkPivot.G4aAt` says "(instance: 1023 under the code's encoding,
`rowVec 1023 = allTrue`)".  That is wrong for G4a.  The code's padding guard `guard4.padding_rank`
subtracts physical row 0 (`raw[0]`), and the writer's dependent cell for the `h1_padding` mask is
row 0 (`first_inactive_row`).  The instance is therefore `pivotRow = 0`: `G4aAt 0 g ↔ G4a g`
(`G4aAt_zero`, by `Iff.rfl`).  Row 1023 is the dependent row of the TRACE guard
(`guard_private_rank`, `trace_guard`), a different object (`EarlyTraceGuard`, `trace_guard_rank`);
it does not lie in `paddingRows ∪ {0}`, so `G4aAt 1023` would be a chart outside the h1_padding
mask's support, which `outside_chart_counterexample` shows is unsound.

The statements below are the corrected instance, with `SearchRankIsLinearRank` discharged
(`PTOP.SearchRank.searchRankIsLinearRank`).  Source helper statements only. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace PTOP.SearchRank
open PTOP.EndLink (GuardMatrices G4a)
open PTOP.EndLinkPivot (G4aAt G4aAt_zero)
open PTOP.GuardChartPivot

variable {f K E : Type*} [Field f] [Field K] [Field E]

/-- The instance of the pivot-parametric guard is row 0, not row 1023. -/
theorem G4aAt_instance_row_zero (g : GuardMatrices f K E) : G4aAt 0 g ↔ G4a g := G4aAt_zero g

/-- The support of the corrected instance: the 94 padding rows together with row 0. -/
theorem padding_support_row_zero (g : GuardMatrices f K E) :
    paddingSupport g 0 = insert 0 (Finset.univ.image g.paddingRows) := rfl

/-- The original G4a (row 0) is the carrier's functionals having rank 94 on `PADDING ∪ {0}`, with no
search-rank hypothesis. -/
theorem G4a_iff_carrier_rank_row_zero (g : GuardMatrices f K E) (raw : Fin 1024 → Fin 94 → K)
    (hE : PaddingEntriesAreChart g 0 raw) (hI : PaddingRowsInjective g) :
    G4a g ↔
      ((∀ j, g.paddingRows j ≠ 0 ∧ g.inactive (g.paddingRows j) = true) ∧
        Module.finrank K (LinearMap.range (functionals (paddingSupport g 0) raw)) = 94) :=
  (G4aAt_zero g).symm.trans (G4aAt_iff_carrier_rank' g 0 raw hE hI)

/-- Rank 94 is onto the 94 columns. -/
theorem G4a_iff_carrier_surjective_row_zero (g : GuardMatrices f K E) (raw : Fin 1024 → Fin 94 → K)
    (hE : PaddingEntriesAreChart g 0 raw) (hI : PaddingRowsInjective g) :
    G4a g ↔
      ((∀ j, g.paddingRows j ≠ 0 ∧ g.inactive (g.paddingRows j) = true) ∧
        Function.Surjective (functionals (paddingSupport g 0) raw)) :=
  (G4aAt_zero g).symm.trans (G4aAt_iff_carrier_surjective g 0 raw hE hI (searchRankIsLinearRank g))

end PTOP.SearchRank
#print axioms PTOP.SearchRank.G4a_iff_carrier_rank_row_zero
#print axioms PTOP.SearchRank.G4a_iff_carrier_surjective_row_zero
