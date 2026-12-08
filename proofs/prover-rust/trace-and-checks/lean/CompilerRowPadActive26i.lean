import CompilerRowPadActive26h
import CompilerRowCopyRegistry25
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
open I2
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The forest h1 padding mask step, on success, leaves the helper cell unchanged (as a field element) at every
endpoint row of every scheduled copy link: such a row is active (`copy_active_rows_cover26`, which uses the
adopted `sort_unstable` / `dedup` / `reserve` contents rows) and the padding is zero on active rows
(`padding_for_active26`, the guard of `any_active_row_masked`). -/
theorem h1_padding_active26 (platform : I1.PlatformWord64) (contents : StdVecTryReserveExactContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (h1 padding s6 : Slice aspis_core.field.QM31)
    (h : apply_pool_v1_pair_forest_h1_padding_mask_v1 h1 padding = ok (core.result.Result.Ok (), s6)) :
    ∀ x ∈ forestModelRows10, ∀ r, (r = x.producer_row.val ∨ r = x.consumer_row.val) →
      CanonQM31 h1.val[r]! → absQM31 s6.val[r]! = absQM31 h1.val[r]! := by
  unfold apply_pool_v1_pair_forest_h1_padding_mask_v1 at h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  cases r
  case Err e =>
    exfalso
    simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
  case Ok active =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    have hc := copy_active_rows_cover26 platform contents sortRow dedupRow active hr
    intro x hx r hrx hcan
    have hl : r < 1024 := by
      rcases hrx with rfl | rfl
      · exact (forest_rows_ok25 x hx).1
      · exact (forest_rows_ok25 x hx).2.1
    have hact : active.val[r]! = true := by
      rcases hrx with rfl | rfl
      · exact (hc x hx).1
      · exact (hc x hx).2
    exact padding_for_active26 platform h1 padding s6 active h r hl hact hcan
end I3
