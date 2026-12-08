import RegistryShiftTotal10
import RegistryLegacy10
import StdReserveSuccess10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_statement.pool_v1.pair_forest_hiding
set_option backward.isDefEq.respectTransparency false

def forestBeforeVec10 : alloc.vec.Vec PoolV1PairCopyRowLinkV1 :=
  alloc.vec.Vec.from forestBeforeRows10 (by
    have eq : forestBeforeRows10.length = 64 := by
      simpa [forestBeforeRows10] using legacy_non_path_count10
    rw [eq]
    scalar_tac)

theorem shifted_legacy10 (platform : I1.PlatformWord64) :
    build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 legacyNonPathVec10 0#usize = ok forestBeforeVec10 := by
  obtain ⟨out,h,vals⟩ := shifted_schedule_total10 platform legacyNonPathVec10
    (by change legacyNonPath10.length ≤ 200; rw [legacy_non_path_count10]; omega)
  have eq : out = forestBeforeVec10 := by
    apply alloc.vec.Vec.ext
    rw [vals]
    rfl
  simpa only [eq] using h

theorem reserve_rows72_identity10 (contents : StdVecTryReserveExactContents)
    (success : StdVecTryReserveExactRows72Success) (v : alloc.vec.Vec PoolV1PairCopyRowLinkV1)
    (hn : v.val.length = 64) : alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v 72#usize = ok (.Ok (), v) := by
  obtain ⟨out,h⟩ := success v hn
  have eq : out = v := alloc.vec.Vec.ext out v (contents _ _ _ _ _ _ h)
  simpa only [eq] using h

#print axioms shifted_legacy10
#print axioms reserve_rows72_identity10
end I2
