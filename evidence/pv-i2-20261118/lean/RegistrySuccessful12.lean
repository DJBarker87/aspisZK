import RegistryOrigins8
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def RegistrySuccessfulClosure12 : Prop :=
  ∀ registry, build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry) → registry.val.length = 136

theorem registry_success_length12 registry
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) :
    registry.val.length = 136 := by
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
      cases failure <;> simp only [Aeneas.Std.uncurry] at h
      · split at h
        · simp at h
        · cases Result.ok_injective h
          rename_i guard
          simp only [alloc.vec.Vec.len, bne_iff_ne, not_not, UScalar.eq_equiv] at guard
          simpa only [Usize.ofNatCore, UScalar.ofNatCore_val_eq, aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1, show (136#usize).val = 136 from rfl] using guard
      · simp at h
theorem registrySuccessfulClosure12 : RegistrySuccessfulClosure12 := registry_success_length12

#print axioms registry_success_length12
#print axioms registrySuccessfulClosure12
end I2
