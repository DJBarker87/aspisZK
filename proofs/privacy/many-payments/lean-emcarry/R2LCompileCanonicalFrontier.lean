import R2LCompileCanonicalSuperRoot

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Full emitted frontier step: both flags and every node index, including
out-of-range counters, return the symbolic canonicality decision. -/
theorem witness_frontier_step_spec (platform : I1.PlatformWord64)
    (w : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (valid : Bool) (node : Usize) :
    forest_witness_canonical_loop2.body w valid node = digestsStep w.frontier valid node := by
  unfold forest_witness_canonical_loop2.body digestsStep
  simp only [lift, bind_ok, I3.slice_array_length, show (20#usize).val = 20 from rfl]
  by_cases hk : node.val < 20
  · have hs : node < 20#usize := hk
    simp only [hs, hk, ↓reduceIte]
    cases valid
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.false_and]
    · simp only [↓reduceIte, bind_ok, Bool.true_and]
      rw [I2.idx_ok29 w.frontier node hk]
      simp only [bind_ok, digest_spec platform]
  · have hs : ¬ node < 20#usize := hk
    simp only [hs, hk, ↓reduceIte]

theorem witness_frontier_loop_spec (platform : I1.PlatformWord64)
    (w : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (valid : Bool) (node : Usize) :
    forest_witness_canonical_loop2 w valid node =
      ok (decide (valid = true ∧ DigestsTail w.frontier node.val)) := by
  unfold forest_witness_canonical_loop2
  exact digests_loop_spec platform (by decide) w.frontier _
    (witness_frontier_step_spec platform w) valid node

#print axioms witness_frontier_step_spec
#print axioms witness_frontier_loop_spec
end PTOP.R2L.Compile
end
