import HostParents

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 200000

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body

theorem obs_parent_pair_level_loop_body : ∀ hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w).observe =
    Observed.parent_pair_level_loop_body hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w := by
  intro hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body Observed.parent_pair_level_loop_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return]
  all_goals rfl

#print axioms obs_parent_pair_level_loop_body

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop

theorem obs_parent_pair_level_loop : ∀ hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w).observe =
    Observed.parent_pair_level_loop hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w := by
  intro hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop Observed.parent_pair_level_loop
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_parent_pair_level_loop_body]
  all_goals rfl

#print axioms obs_parent_pair_level_loop

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level

theorem obs_parent_pair_level : ∀ hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1).observe =
    Observed.parent_pair_level hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 := by
  intro hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level Observed.parent_pair_level
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_parent_pair_level_loop]
  all_goals rfl

#print axioms obs_parent_pair_level

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body

theorem obs_verify_parents_pair_prefixed_f5_loop_body : ∀ hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level).observe =
    Observed.verify_parents_pair_prefixed_f5_loop_body hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level := by
  intro hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body Observed.verify_parents_pair_prefixed_f5_loop_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_parent_pair_level]
  all_goals rfl

#print axioms obs_verify_parents_pair_prefixed_f5_loop_body

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop

theorem obs_verify_parents_pair_prefixed_f5_loop : ∀ hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level).observe =
    Observed.verify_parents_pair_prefixed_f5_loop hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level := by
  intro hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop Observed.verify_parents_pair_prefixed_f5_loop
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_verify_parents_pair_prefixed_f5_loop_body]
  all_goals rfl

#print axioms obs_verify_parents_pair_prefixed_f5_loop

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5

theorem obs_verify_parents_pair_prefixed_f5 : ∀ hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5 hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1).observe =
    Observed.verify_parents_pair_prefixed_f5 hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1 := by
  intro hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5 Observed.verify_parents_pair_prefixed_f5
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_verify_parents_pair_prefixed_f5_loop]
  all_goals rfl

#print axioms obs_verify_parents_pair_prefixed_f5

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body

theorem obs_merged_tree_pair_f5_loop_body : ∀ proof root0 root1 hash iter idx buf_a0 buf_a1 dup d,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body proof root0 root1 hash iter idx buf_a0 buf_a1 dup d).observe =
    Observed.merged_tree_pair_f5_loop_body proof root0 root1 hash iter idx buf_a0 buf_a1 dup d := by
  intro proof root0 root1 hash iter idx buf_a0 buf_a1 dup d
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body Observed.merged_tree_pair_f5_loop_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_verify_parents_pair_prefixed_f5,
    obs_batch_leaf_into_f5]
  all_goals rfl

#print axioms obs_merged_tree_pair_f5_loop_body

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop

theorem obs_merged_tree_pair_f5_loop : ∀ iter proof root0 root1 hash idx buf_a0 buf_a1 dup d,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop iter proof root0 root1 hash idx buf_a0 buf_a1 dup d).observe =
    Observed.merged_tree_pair_f5_loop iter proof root0 root1 hash idx buf_a0 buf_a1 dup d := by
  intro iter proof root0 root1 hash idx buf_a0 buf_a1 dup d
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop Observed.merged_tree_pair_f5_loop
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_merged_tree_pair_f5_loop_body]
  all_goals rfl

#print axioms obs_merged_tree_pair_f5_loop

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5

theorem obs_merged_tree_pair_f5 : ∀ proof keys root0 root1 hash,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5 proof keys root0 root1 hash).observe =
    Observed.merged_tree_pair_f5 proof keys root0 root1 hash := by
  intro proof keys root0 root1 hash
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5 Observed.merged_tree_pair_f5
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_merged_tree_pair_f5_loop]
  all_goals rfl

#print axioms obs_merged_tree_pair_f5

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5

theorem obs_merged_merkle_f5 : ∀ proof p folded_root hash,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5 proof p folded_root hash).observe =
    Observed.merged_merkle_f5 proof p folded_root hash := by
  intro proof p folded_root hash
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5 Observed.merged_merkle_f5
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_merged_tree_pair_f5,
    obs_merged_tree_f5]
  all_goals rfl

#print axioms obs_merged_merkle_f5

end V2.Refine
