import R2LMaterialMarkRow

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem active_rows_loop_eq (rows : Slice U16) (n : Nat)
    (active : Aeneas.Std.Array Bool 1024#usize) (index : Usize)
    (hn : index.val + n = (Slice.len rows).val) :
    active_rows_loop rows active index = walk (markRow rows) n active index := by
  unfold active_rows_loop
  simpa only [walkLoop, active_rows_body] using
    walk_loop (markRow rows) n (Slice.len rows) index active hn

theorem active_rows_eq (rows : Slice U16) :
    active_rows rows = walk (markRow rows) (Slice.len rows).val
      (Aeneas.Std.Array.repeat 1024#usize false) 0#usize := by
  exact active_rows_loop_eq rows (Slice.len rows).val _ 0#usize (by simp)

theorem forest_active_error
    (c : pool_v1_pair_forest_copy_active_rows.closure_1)
    (e : aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1) :
    pool_v1_pair_forest_copy_active_rows.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once c e = ok .Layout := by
  rfl

theorem forest_active_map (c : pool_v1_pair_forest_copy_active_rows.closure)
    (rows : alloc.vec.Vec U16) :
    pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024.call_once c rows =
      walk (markRow (alloc.vec.Vec.deref rows)) (Slice.len (alloc.vec.Vec.deref rows)).val
        (Aeneas.Std.Array.repeat 1024#usize false) 0#usize := by
  exact active_rows_eq (alloc.vec.Vec.deref rows)

/-- The exact source layout producer remains a named computation. Its failure
is mapped to Layout, while every checked marking outcome remains outer. -/
def forestActive : Result (core.result.Result (Aeneas.Std.Array Bool 1024#usize) StateOnlyMaskBuildError) := do
  let rows ← aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1
  match rows with
  | .Err _ => ok (.Err .Layout)
  | .Ok values => do
    let marked ← walk (markRow (alloc.vec.Vec.deref values))
      (Slice.len (alloc.vec.Vec.deref values)).val (Aeneas.Std.Array.repeat 1024#usize false) 0#usize
    ok (.Ok marked)

theorem forest_active : pool_v1_pair_forest_copy_active_rows = forestActive := by
  unfold pool_v1_pair_forest_copy_active_rows forestActive
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext rows
  cases rows <;> simp only [core.result.Result.map, core.result.Result.map_err,
    forest_active_error, forest_active_map, bind_tc_eq, bind_ok, Aeneas.Std.bind_assoc]
  all_goals first | rfl | skip

#print axioms active_rows_loop_eq
#print axioms active_rows_eq
#print axioms forest_active_error
#print axioms forest_active_map
#print axioms forest_active
end PTOP.R2L.Material
end
