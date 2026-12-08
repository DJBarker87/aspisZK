import R2LMaterialMarkRows

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Forest wrapper with exact layout-producing computations, finite checked
active marking and finite material sampling. Layout errors keep the input store. -/
def buildForest {H S : Type} (dg : aspis_core.digest.Digest32 H)
    (ns : StateOnlyMaskNonceStore S) (hash : H) (binding : Aeneas.Std.Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (entropy : Aeneas.Std.Array U8 32#usize) (store : S) :
    Result ((core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × S) := do
  if context.mask_layout_fingerprint !=
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1 then
    ok (.Err .Layout, store)
  else if context.layout_factor_fingerprint !=
      aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 then
    ok (.Err .Layout, store)
  else do
    let cells ← aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1
    match cells with
    | .Err _ => ok (.Err .Layout, store)
    | .Ok values => do
      let active ← forestActive
      tryKept active store fun flags =>
        buildMaterial dg ns hash binding context entropy store (alloc.vec.Vec.deref values) flags

theorem build_forest {H S : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (ns : StateOnlyMaskNonceStore S) (hash : H)
    (binding : Aeneas.Std.Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (entropy : Aeneas.Std.Array U8 32#usize) (store : S) :
    build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref dg ns hash binding context entropy store =
      buildForest dg ns hash binding context entropy store := by
  unfold build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref buildForest
  split <;> (first | rfl | skip)
  split <;> (first | rfl | skip)
  simp only [bind_tc_eq]
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext cells
  cases cells <;> simp only [forest_layout_map, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, forest_active, build_material platform, tryKept_match]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind forestActive k)
  funext active
  cases active <;> simp only [bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

#print axioms build_forest
end PTOP.R2L.Material
end
