import CompilerRowPadActive26g
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
open I2
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem copy_active_rows_cover26 (platform : I1.PlatformWord64) (contents : StdVecTryReserveExactContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (active : Array Bool 1024#usize)
    (h : pool_v1_pair_forest_copy_active_rows = ok (core.result.Result.Ok active)) :
    ∀ x ∈ forestModelRows10, active.val[x.producer_row.val]! = true ∧ active.val[x.consumer_row.val]! = true := by
  unfold pool_v1_pair_forest_copy_active_rows at h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  cases r
  case Err e =>
    exfalso
    simp [core.result.Result.map,core.result.Result.map_err,bind_tc_eq,bind_ok,
      pool_v1_pair_forest_copy_active_rows.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once] at h
  case Ok rows =>
    unfold core.result.Result.map at h
    obtain ⟨mapped,hmap,h⟩ := I1.bind_returns _ _ _ h
    dsimp only at hmap
    obtain ⟨m,hm,hmap⟩ := I1.bind_returns _ _ _ hmap
    have em := Result.ok_injective hmap
    subst em
    unfold core.result.Result.map_err at h
    dsimp only at h
    have e2 : m = active := core.result.Result.Ok.inj (Result.ok_injective h)
    subst e2
    unfold pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024.call_once at hm
    have hsp := active_rows_spec26 platform _ _ hm
    have hc := active_rows_v1_cover26 platform contents sortRow dedupRow rows hr
    intro x hx
    obtain ⟨a,b⟩ := hc x hx
    exact ⟨hsp _ (by rw [vec_deref_val]; exact a),hsp _ (by rw [vec_deref_val]; exact b)⟩
end I3
