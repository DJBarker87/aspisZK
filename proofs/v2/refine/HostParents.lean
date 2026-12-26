import HostRounds

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 200000

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5

theorem obs_batch_leaf_into_f5 : ∀ hash tree q out,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5 hash tree q out).observe =
    Observed.batch_leaf_into_f5 hash tree q out := by
  intro hash tree q out
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5 Observed.batch_leaf_into_f5
  generalize tree.val = u
  rcases u with _ | _ | u <;> expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return]
  all_goals rfl

#print axioms obs_batch_leaf_into_f5

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body

theorem obs_parent_level_loop_body : ∀ hash n nodes_len src nodes ix «at» sib_buf dst i w,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body hash n nodes_len src nodes ix «at» sib_buf dst i w).observe =
    Observed.parent_level_loop_body hash n nodes_len src nodes ix «at» sib_buf dst i w := by
  intro hash n nodes_len src nodes ix «at» sib_buf dst i w
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body Observed.parent_level_loop_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return]
  all_goals rfl

#print axioms obs_parent_level_loop_body

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop

theorem obs_parent_level_loop : ∀ hash ix n «at» sib_buf nodes_len src dst nodes i w,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop hash ix n «at» sib_buf nodes_len src dst nodes i w).observe =
    Observed.parent_level_loop hash ix n «at» sib_buf nodes_len src dst nodes i w := by
  intro hash ix n «at» sib_buf nodes_len src dst nodes i w
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop Observed.parent_level_loop
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_parent_level_loop_body]
  all_goals rfl

#print axioms obs_parent_level_loop

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.parent_level

theorem obs_parent_level : ∀ hash ix n «at» sib_buf nodes_len src dst nodes,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level hash ix n «at» sib_buf nodes_len src dst nodes).observe =
    Observed.parent_level hash ix n «at» sib_buf nodes_len src dst nodes := by
  intro hash ix n «at» sib_buf nodes_len src dst nodes
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level Observed.parent_level
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_parent_level_loop]
  all_goals rfl

#print axioms obs_parent_level

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body

theorem obs_verify_parents_prefixed_f5_loop_body : ∀ hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level).observe =
    Observed.verify_parents_prefixed_f5_loop_body hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level := by
  intro hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body Observed.verify_parents_prefixed_f5_loop_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_parent_level]
  all_goals rfl

#print axioms obs_verify_parents_prefixed_f5_loop_body

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop

theorem obs_verify_parents_prefixed_f5_loop : ∀ hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level).observe =
    Observed.verify_parents_prefixed_f5_loop hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level := by
  intro hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop Observed.verify_parents_prefixed_f5_loop
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_verify_parents_prefixed_f5_loop_body]
  all_goals rfl

#print axioms obs_verify_parents_prefixed_f5_loop

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5

theorem obs_verify_parents_prefixed_f5 : ∀ hash root ix buf_a n nodes,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5 hash root ix buf_a n nodes).observe =
    Observed.verify_parents_prefixed_f5 hash root ix buf_a n nodes := by
  intro hash root ix buf_a n nodes
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5 Observed.verify_parents_prefixed_f5
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_verify_parents_prefixed_f5_loop]
  all_goals rfl

#print axioms obs_verify_parents_prefixed_f5

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body

theorem obs_merged_tree_f5_loop_body : ∀ proof root tree hash iter idx buf_a dup d,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body proof root tree hash iter idx buf_a dup d).observe =
    Observed.merged_tree_f5_loop_body proof root tree hash iter idx buf_a dup d := by
  intro proof root tree hash iter idx buf_a dup d
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body Observed.merged_tree_f5_loop_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_verify_parents_prefixed_f5,
    obs_batch_leaf_into_f5]
  all_goals rfl

#print axioms obs_merged_tree_f5_loop_body

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop

theorem obs_merged_tree_f5_loop : ∀ iter proof root tree hash idx buf_a dup d,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop iter proof root tree hash idx buf_a dup d).observe =
    Observed.merged_tree_f5_loop iter proof root tree hash idx buf_a dup d := by
  intro iter proof root tree hash idx buf_a dup d
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop Observed.merged_tree_f5_loop
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_merged_tree_f5_loop_body]
  all_goals rfl

#print axioms obs_merged_tree_f5_loop

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5

theorem obs_merged_tree_f5 : ∀ proof keys root tree hash,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5 proof keys root tree hash).observe =
    Observed.merged_tree_f5 proof keys root tree hash := by
  intro proof keys root tree hash
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5 Observed.merged_tree_f5
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_merged_tree_f5_loop]
  all_goals rfl

#print axioms obs_merged_tree_f5

end V2.Refine
