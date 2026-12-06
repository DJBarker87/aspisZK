import AspisPoolHashAuthenticatedWriteStep4
import AspisPoolHashFrontierIter4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment.Codecs AspisRefine.Pool
attribute [local irreducible] slicePut4

theorem authenticated_write_suffix4 (a : Frontier12) (bytes : Slice U8)
    (length : bytes.val.length = 688) (i : Usize) (bound : i.val ≤ 20) :
    ∃ out, pair_forest.encode_lane_from_authenticated_result_v1_loop2 (frontierIter a i) bytes = .ok out ∧
      out.val.length = 688 := by
  by_cases small : i.val < 20
  · have next := (frontier_indices i small).2.2.2
    have length' : (slicePut4 bytes length i.val (a.val[i.val]'(by simp; omega))).val.length = 688 := by
      unfold slicePut4
      simp [length]
    obtain ⟨out,rest,outLength⟩ := authenticated_write_suffix4 a _ length' (Usize.wrapping_add i 1#usize) (by omega)
    refine ⟨out,?_,outLength⟩
    unfold pair_forest.encode_lane_from_authenticated_result_v1_loop2
    rw [loop.eq_1]
    try dsimp only
    rw [authenticated_write_step4 a bytes length i small,bind_ok]
    exact rest
  · refine ⟨bytes,?_,length⟩
    unfold pair_forest.encode_lane_from_authenticated_result_v1_loop2
    rw [loop.eq_1]
    try dsimp only
    unfold pair_forest.encode_lane_from_authenticated_result_v1_loop2.body
    rw [frontier_done4 a i (by omega)]
    simp [bind_tc_eq]
termination_by 20-i.val
decreasing_by
  have := (frontier_indices i small).2.2.2
  omega

#print axioms authenticated_write_suffix4
end AspisRefine.PoolHash4
end
