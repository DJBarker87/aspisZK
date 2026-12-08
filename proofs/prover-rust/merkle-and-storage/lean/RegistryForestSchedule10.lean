import RegistryBeforeReserve10
import RegistryPathTotal10
import RegistryForestSafe10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_statement.pool_v1.pair_forest_hiding
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def forestVec10 : alloc.vec.Vec PoolV1PairCopyRowLinkV1 :=
  alloc.vec.Vec.from forestModelRows10 (by rw [forest_model_length10]; scalar_tac)

theorem forest_path_append10 (platform : I1.PlatformWord64) :
    build_pool_v1_pair_forest_copy_row_schedule_v1_loop1 forestBeforeVec10 none 0#usize = ok (forestVec10,none) := by
  obtain ⟨out,h,vals⟩ := append_path_rows_total10 platform forestBeforeVec10
    (by change (legacyNonPath10.map shiftScheduled10).length ≤ 200; simp [legacy_non_path_count10])
  have eq : out = forestVec10 := by
    apply alloc.vec.Vec.ext
    rw [vals]
    rfl
  simpa only [eq] using h

theorem forest_schedule_returns10 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents) (success : StdVecTryReserveExactRows72Success) :
    build_pool_v1_pair_forest_copy_row_schedule_v1 = ok (.Ok forestVec10) := by
  have hreserve := reserve_rows72_identity10 contents success forestBeforeVec10
    (by change (legacyNonPath10.map shiftScheduled10).length = 64; simp [legacy_non_path_count10])
  obtain ⟨pc,hcounts⟩ := endpoint_counts_total10 (alloc.vec.Vec.deref forestVec10)
    (by simpa [alloc.vec.Vec.deref,forestVec10] using forest_endpoint_safe10)
  have hforest : aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts (alloc.vec.Vec.deref forestVec10) = ok (.Ok pc) := by
    rw [forest_counts_eq_legacy10]
    exact hcounts
  have mul : Usize.wrapping_mul 3#usize POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 = 72#usize := by
    apply UScalar.eq_of_val_eq
    unfold POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1
    exact PlatformWord.usize_wrapping_mul_val 3#usize 24#usize (by decide)
  unfold build_pool_v1_pair_forest_copy_row_schedule_v1
  rw [legacy_schedule_returns10 platform]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  rw [stripped_legacy10 platform]
  simp only [bind_tc_eq,bind_ok]
  rw [shifted_legacy10 platform]
  simp only [lift,bind_tc_eq,bind_ok,mul]
  rw [hreserve]
  simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
  rw [forest_path_append10 platform]
  simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
  have hlen : forestVec10.val.length = 136 := forest_model_length10
  simp only [alloc.vec.Vec.len,hlen,POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1]
  try simp only [show ¬136#usize != 136#usize by decide,↓reduceIte]
  rw [hforest]
  simp [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]

#print axioms forest_path_append10
#print axioms forest_schedule_returns10
end I2
