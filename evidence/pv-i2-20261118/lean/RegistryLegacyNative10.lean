import RegistryNativeLoop10
import RegistryLegacy10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem legacy_registry_returns10 (platform : I1.PlatformWord64) :
    ∃ registry, build_pool_v1_pair_copy_registry_v1 = ok (.Ok registry) ∧
      List.Forall₂ NativeRowImage10 legacyRows10 registry.val ∧ registry.val.length = 127 := by
  obtain ⟨out,h,images⟩ := legacy_registry_loop_total10 legacyVec10 (by decide)
    (by simpa [legacyVec10] using legacy_rows_consistent10)
  change List.Forall₂ NativeRowImage10 legacyRows10 out.val at images
  have hlen : out.val.length = 127 := by
    have he := images.length_eq
    rw [legacy_rows_length10] at he
    omega
  refine ⟨out,?_,images,hlen⟩
  unfold build_pool_v1_pair_copy_registry_v1
  rw [legacy_schedule_returns10 platform]
  simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq,bind_ok,alloc.vec.IntoIteratorVec.into_iter,alloc.vec.Vec.with_capacity]
  rw [h]
  simp [alloc.vec.Vec.len,hlen,aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1,
    bind_tc_eq,bind_ok]

#print axioms legacy_registry_returns10
end I2
