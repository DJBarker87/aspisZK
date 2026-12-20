import DispatchParents

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem dispatch_parent_pair_level_loop_body (handler : Handler) : ∀ hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body (dispatch handler) hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w := by
  intro hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body
  expandBranches
  all_goals simp only [Program.run,
    run_if,
    run_dite,
    run_option,
    run_result,
    run_branch,
    observe_tuple,
    erase_tuple,
    Aeneas.Std.uncurry,
    eq_rec_constant]
  all_goals rfl

#print axioms dispatch_parent_pair_level_loop_body

theorem dispatch_parent_pair_level_loop (handler : Handler) : ∀ hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop (dispatch handler) hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w := by
  intro hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop
  expandBranches
  all_goals simp only [Program.run,
    run_if,
    run_dite,
    run_option,
    run_result,
    run_branch,
    observe_tuple,
    erase_tuple,
    Aeneas.Std.uncurry,
    eq_rec_constant,
    dispatch_parent_pair_level_loop_body]
  all_goals rfl

#print axioms dispatch_parent_pair_level_loop

theorem dispatch_parent_pair_level (handler : Handler) : ∀ hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level (dispatch handler) hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 := by
  intro hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level
  expandBranches
  all_goals simp only [Program.run,
    run_if,
    run_dite,
    run_option,
    run_result,
    run_branch,
    observe_tuple,
    erase_tuple,
    Aeneas.Std.uncurry,
    eq_rec_constant,
    dispatch_parent_pair_level_loop]
  all_goals rfl

#print axioms dispatch_parent_pair_level

theorem dispatch_verify_parents_pair_prefixed_f5_loop_body (handler : Handler) : ∀ hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body (dispatch handler) hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level := by
  intro hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body
  expandBranches
  all_goals simp only [Program.run,
    run_if,
    run_dite,
    run_option,
    run_result,
    run_branch,
    observe_tuple,
    erase_tuple,
    Aeneas.Std.uncurry,
    eq_rec_constant,
    dispatch_parent_pair_level]
  all_goals rfl

#print axioms dispatch_verify_parents_pair_prefixed_f5_loop_body

theorem dispatch_verify_parents_pair_prefixed_f5_loop (handler : Handler) : ∀ hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop (dispatch handler) hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level := by
  intro hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop
  expandBranches
  all_goals simp only [Program.run,
    run_if,
    run_dite,
    run_option,
    run_result,
    run_branch,
    observe_tuple,
    erase_tuple,
    Aeneas.Std.uncurry,
    eq_rec_constant,
    dispatch_verify_parents_pair_prefixed_f5_loop_body]
  all_goals rfl

#print axioms dispatch_verify_parents_pair_prefixed_f5_loop

theorem dispatch_verify_parents_pair_prefixed_f5 (handler : Handler) : ∀ hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5 hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5 (dispatch handler) hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1 := by
  intro hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5 aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5
  expandBranches
  all_goals simp only [Program.run,
    run_if,
    run_dite,
    run_option,
    run_result,
    run_branch,
    observe_tuple,
    erase_tuple,
    Aeneas.Std.uncurry,
    eq_rec_constant,
    dispatch_verify_parents_pair_prefixed_f5_loop]
  all_goals rfl

#print axioms dispatch_verify_parents_pair_prefixed_f5

theorem dispatch_merged_tree_pair_f5_loop_body (handler : Handler) : ∀ proof root0 root1 hash iter idx buf_a0 buf_a1 dup d,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body proof root0 root1 hash iter idx buf_a0 buf_a1 dup d).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body (dispatch handler) proof root0 root1 hash iter idx buf_a0 buf_a1 dup d := by
  intro proof root0 root1 hash iter idx buf_a0 buf_a1 dup d
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body
  expandBranches
  all_goals simp only [Program.run,
    run_if,
    run_dite,
    run_option,
    run_result,
    run_branch,
    observe_tuple,
    erase_tuple,
    Aeneas.Std.uncurry,
    eq_rec_constant,
    dispatch_verify_parents_pair_prefixed_f5,
    dispatch_batch_leaf_into_f5]
  all_goals rfl

#print axioms dispatch_merged_tree_pair_f5_loop_body

theorem dispatch_merged_tree_pair_f5_loop (handler : Handler) : ∀ iter proof root0 root1 hash idx buf_a0 buf_a1 dup d,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop iter proof root0 root1 hash idx buf_a0 buf_a1 dup d).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop (dispatch handler) iter proof root0 root1 hash idx buf_a0 buf_a1 dup d := by
  intro iter proof root0 root1 hash idx buf_a0 buf_a1 dup d
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop
  expandBranches
  all_goals simp only [Program.run,
    run_if,
    run_dite,
    run_option,
    run_result,
    run_branch,
    observe_tuple,
    erase_tuple,
    Aeneas.Std.uncurry,
    eq_rec_constant,
    dispatch_merged_tree_pair_f5_loop_body]
  all_goals rfl

#print axioms dispatch_merged_tree_pair_f5_loop

theorem dispatch_merged_tree_pair_f5 (handler : Handler) : ∀ proof keys root0 root1 hash,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5 proof keys root0 root1 hash).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5 (dispatch handler) proof keys root0 root1 hash := by
  intro proof keys root0 root1 hash
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5 aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5
  expandBranches
  all_goals simp only [Program.run,
    run_if,
    run_dite,
    run_option,
    run_result,
    run_branch,
    observe_tuple,
    erase_tuple,
    Aeneas.Std.uncurry,
    eq_rec_constant,
    dispatch_merged_tree_pair_f5_loop]
  all_goals rfl

#print axioms dispatch_merged_tree_pair_f5

theorem dispatch_merged_merkle_f5 (handler : Handler) : ∀ proof p folded_root hash,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5 proof p folded_root hash).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5 (dispatch handler) proof p folded_root hash := by
  intro proof p folded_root hash
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5 aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5
  expandBranches
  all_goals simp only [Program.run,
    run_if,
    run_dite,
    run_option,
    run_result,
    run_branch,
    observe_tuple,
    erase_tuple,
    Aeneas.Std.uncurry,
    eq_rec_constant,
    dispatch_merged_tree_pair_f5,
    dispatch_merged_tree_f5]
  all_goals rfl

#print axioms dispatch_merged_merkle_f5

end V2.Refine
