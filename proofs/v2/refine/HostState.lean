import HostPair

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 200000

reflect_execution aspis_r1_cost_probe.f5w24_verify.read_row

theorem obs_read_row : ∀ row sem_prefix «at» hash state running,
    (Code.aspis_r1_cost_probe.f5w24_verify.read_row row sem_prefix «at» hash state running).observe =
    Observed.read_row row sem_prefix «at» hash state running := by
  intro row sem_prefix «at» hash state running
  unfold Code.aspis_r1_cost_probe.f5w24_verify.read_row Observed.read_row
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return]
  all_goals rfl

#print axioms obs_read_row

reflect_execution aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body

theorem obs_read_rows_loop_body : ∀ sem_prefix hash iter state wide alpha running «at»,
    (Code.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body sem_prefix hash iter state wide alpha running «at»).observe =
    Observed.read_rows_loop_body sem_prefix hash iter state wide alpha running «at» := by
  intro sem_prefix hash iter state wide alpha running «at»
  unfold Code.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body Observed.read_rows_loop_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_read_row]
  all_goals rfl

#print axioms obs_read_rows_loop_body

reflect_execution aspis_r1_cost_probe.f5w24_verify.read_rows_loop

theorem obs_read_rows_loop : ∀ iter sem_prefix hash state wide alpha running «at»,
    (Code.aspis_r1_cost_probe.f5w24_verify.read_rows_loop iter sem_prefix hash state wide alpha running «at»).observe =
    Observed.read_rows_loop iter sem_prefix hash state wide alpha running «at» := by
  intro iter sem_prefix hash state wide alpha running «at»
  unfold Code.aspis_r1_cost_probe.f5w24_verify.read_rows_loop Observed.read_rows_loop
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_read_rows_loop_body]
  all_goals rfl

#print axioms obs_read_rows_loop

reflect_execution aspis_r1_cost_probe.f5w24_verify.read_rows

theorem obs_read_rows : ∀ sem_prefix hash state wide alpha,
    (Code.aspis_r1_cost_probe.f5w24_verify.read_rows sem_prefix hash state wide alpha).observe =
    Observed.read_rows sem_prefix hash state wide alpha := by
  intro sem_prefix hash state wide alpha
  unfold Code.aspis_r1_cost_probe.f5w24_verify.read_rows Observed.read_rows
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_read_rows_loop]
  all_goals rfl

#print axioms obs_read_rows

reflect_execution aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices

theorem obs_read_state_f5_with_slices : ∀ «public» slices sem_prefix hash,
    (Code.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices «public» slices sem_prefix hash).observe =
    Observed.read_state_f5_with_slices «public» slices sem_prefix hash := by
  intro «public» slices sem_prefix hash
  unfold Code.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices Observed.read_state_f5_with_slices
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_read_rows]
  all_goals rfl

#print axioms obs_read_state_f5_with_slices

end V2.Refine
