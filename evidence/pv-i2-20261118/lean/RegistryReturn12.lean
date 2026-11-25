import RegistryOrigins8
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem registry_origins_return12 registry
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) :
    ∃ legacy schedule,
      aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1 = ok (.Ok schedule) ∧
      build_pool_v1_pair_copy_registry_v1 = ok (.Ok legacy) ∧
      RegistryOrigins8 legacy schedule registry := by
  unfold build_pool_v1_pair_forest_copy_registry_v1 at h
  obtain ⟨legacy,hl,h⟩ := I1.bind_returns _ _ _ h
  cases legacy <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h
  case Err e => simp at h
  case Ok legacy =>
    obtain ⟨schedule,hs,h⟩ := I1.bind_returns _ _ _ h
    cases schedule <;> simp only [core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
    case Err e =>
      simp [build_pool_v1_pair_forest_copy_registry_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1PoolV1PairTraceErrorV1.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    case Ok schedule =>
      obtain ⟨⟨out,failure⟩,ho,h⟩ := I1.bind_returns _ _ _ h
      have origins := registry_loop_origins8 legacy schedule _ none 0#usize out failure
        (by intro l hl; simp [alloc.vec.Vec.with_capacity] at hl) ho
      cases failure <;> simp only [Aeneas.Std.uncurry] at h
      · split at h
        · simp at h
        · cases Result.ok_injective h
          exact ⟨legacy,schedule,hs,hl,origins⟩
      · simp at h
#print axioms registry_origins_return12
end I2
