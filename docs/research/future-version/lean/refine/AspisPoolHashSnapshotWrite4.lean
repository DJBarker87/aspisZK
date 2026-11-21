import AspisPoolHashSnapshotWriteStep4
import AspisPoolHashFrontierIter4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment.Codecs AspisRefine.Pool
attribute [local irreducible] snapshotPut4

theorem snapshot_write_suffix4 (a : Frontier12) (bytes : Slice U8)
    (length : bytes.val.length = 800) (i : Usize) (bound : i.val ≤ 20) :
    ∃ out, aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop (frontierIter a i) bytes = .ok out ∧
      out.val.length = 800 := by
  by_cases small : i.val < 20
  · have next := (snapshot_indices4 i small).2.2.2
    have length' : (snapshotPut4 bytes length i.val (a.val[i.val]'(by simp; omega))).val.length = 800 := by
      unfold snapshotPut4
      simp [length]
    obtain ⟨out,rest,outLength⟩ := snapshot_write_suffix4 a _ length' (Usize.wrapping_add i 1#usize) (by omega)
    refine ⟨out,?_,outLength⟩
    unfold aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop
    rw [loop.eq_1]
    try dsimp only
    rw [snapshot_write_step4 a bytes length i small,bind_ok]
    exact rest
  · refine ⟨bytes,?_,length⟩
    unfold aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop
    rw [loop.eq_1]
    try dsimp only
    unfold aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_live_snapshot_v1_loop.body
    rw [frontier_done4 a i (by omega)]
    simp [bind_tc_eq]
termination_by 20-i.val
decreasing_by
  have := (snapshot_indices4 i small).2.2.2
  omega

#print axioms snapshot_write_suffix4
end AspisRefine.PoolHash4
end
