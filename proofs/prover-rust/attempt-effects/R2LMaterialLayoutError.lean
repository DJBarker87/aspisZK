import R2LMaterialBuild

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false

/-- The emitted layout conversion deliberately forgets which layout error arose. -/
theorem forest_layout_error {H S : Type} (dg : aspis_core.digest.Digest32 H)
    (ns : StateOnlyMaskNonceStore S)
    (c : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure H S)
    (e : aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1) :
    build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once dg ns c e =
      ok .Layout := by
  rfl

/-- All Rust outcomes of the layout map; outer effects remain in the caller. -/
theorem forest_layout_map {H S A : Type} (dg : aspis_core.digest.Digest32 H)
    (ns : StateOnlyMaskNonceStore S)
    (r : core.result.Result A aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1) :
    core.result.Result.map_err
      (build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError dg ns) r () =
      ok (match r with | .Ok a => .Ok a | .Err _ => .Err StateOnlyMaskBuildError.Layout) := by
  cases r <;> simp only [core.result.Result.map_err,
    build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError,
    forest_layout_error, bind_tc_eq, bind_ok]

#print axioms forest_layout_error
#print axioms forest_layout_map
end PTOP.R2L.Material
end
