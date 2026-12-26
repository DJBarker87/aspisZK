import DispatchRounds

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem dispatch_batch_leaf_into_f5 (handler : Handler) : ∀ hash tree q out,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5 hash tree q out).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5 (dispatch handler) hash tree q out := by
  intro hash tree q out
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5 aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5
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

#print axioms dispatch_batch_leaf_into_f5

theorem dispatch_parent_level_loop_body (handler : Handler) : ∀ hash n nodes_len src nodes ix «at» sib_buf dst i w,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body hash n nodes_len src nodes ix «at» sib_buf dst i w).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body (dispatch handler) hash n nodes_len src nodes ix «at» sib_buf dst i w := by
  intro hash n nodes_len src nodes ix «at» sib_buf dst i w
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body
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

#print axioms dispatch_parent_level_loop_body

theorem dispatch_parent_level_loop (handler : Handler) : ∀ hash ix n «at» sib_buf nodes_len src dst nodes i w,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop hash ix n «at» sib_buf nodes_len src dst nodes i w).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop (dispatch handler) hash ix n «at» sib_buf nodes_len src dst nodes i w := by
  intro hash ix n «at» sib_buf nodes_len src dst nodes i w
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop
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
    dispatch_parent_level_loop_body]
  all_goals rfl

#print axioms dispatch_parent_level_loop

theorem dispatch_parent_level (handler : Handler) : ∀ hash ix n «at» sib_buf nodes_len src dst nodes,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level hash ix n «at» sib_buf nodes_len src dst nodes).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.parent_level (dispatch handler) hash ix n «at» sib_buf nodes_len src dst nodes := by
  intro hash ix n «at» sib_buf nodes_len src dst nodes
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level aspis_r1_cost_probe.f5w24_one_tx.parent_level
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
    dispatch_parent_level_loop]
  all_goals rfl

#print axioms dispatch_parent_level

theorem dispatch_verify_parents_prefixed_f5_loop_body (handler : Handler) : ∀ hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body (dispatch handler) hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level := by
  intro hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body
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
    dispatch_parent_level]
  all_goals rfl

#print axioms dispatch_verify_parents_prefixed_f5_loop_body

theorem dispatch_verify_parents_prefixed_f5_loop (handler : Handler) : ∀ hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop (dispatch handler) hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level := by
  intro hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop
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
    dispatch_verify_parents_prefixed_f5_loop_body]
  all_goals rfl

#print axioms dispatch_verify_parents_prefixed_f5_loop

theorem dispatch_verify_parents_prefixed_f5 (handler : Handler) : ∀ hash root ix buf_a n nodes,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5 hash root ix buf_a n nodes).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5 (dispatch handler) hash root ix buf_a n nodes := by
  intro hash root ix buf_a n nodes
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5 aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5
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
    dispatch_verify_parents_prefixed_f5_loop]
  all_goals rfl

#print axioms dispatch_verify_parents_prefixed_f5

theorem dispatch_merged_tree_f5_loop_body (handler : Handler) : ∀ proof root tree hash iter idx buf_a dup d,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body proof root tree hash iter idx buf_a dup d).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body (dispatch handler) proof root tree hash iter idx buf_a dup d := by
  intro proof root tree hash iter idx buf_a dup d
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body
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
    dispatch_verify_parents_prefixed_f5,
    dispatch_batch_leaf_into_f5]
  all_goals rfl

#print axioms dispatch_merged_tree_f5_loop_body

theorem dispatch_merged_tree_f5_loop (handler : Handler) : ∀ iter proof root tree hash idx buf_a dup d,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop iter proof root tree hash idx buf_a dup d).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop (dispatch handler) iter proof root tree hash idx buf_a dup d := by
  intro iter proof root tree hash idx buf_a dup d
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop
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
    dispatch_merged_tree_f5_loop_body]
  all_goals rfl

#print axioms dispatch_merged_tree_f5_loop

theorem dispatch_merged_tree_f5 (handler : Handler) : ∀ proof keys root tree hash,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5 proof keys root tree hash).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5 (dispatch handler) proof keys root tree hash := by
  intro proof keys root tree hash
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5 aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5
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
    dispatch_merged_tree_f5_loop]
  all_goals rfl

#print axioms dispatch_merged_tree_f5

end V2.Refine
