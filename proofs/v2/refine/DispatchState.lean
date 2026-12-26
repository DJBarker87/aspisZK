import DispatchPair

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem dispatch_read_row (handler : Handler) : ∀ row sem_prefix «at» hash state running,
    (Code.aspis_r1_cost_probe.f5w24_verify.read_row row sem_prefix «at» hash state running).run handler =
    aspis_r1_cost_probe.f5w24_verify.read_row (dispatch handler) row sem_prefix «at» hash state running := by
  intro row sem_prefix «at» hash state running
  unfold Code.aspis_r1_cost_probe.f5w24_verify.read_row aspis_r1_cost_probe.f5w24_verify.read_row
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

#print axioms dispatch_read_row

theorem dispatch_read_rows_loop_body (handler : Handler) : ∀ sem_prefix hash iter state wide alpha running «at»,
    (Code.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body sem_prefix hash iter state wide alpha running «at»).run handler =
    aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body (dispatch handler) sem_prefix hash iter state wide alpha running «at» := by
  intro sem_prefix hash iter state wide alpha running «at»
  unfold Code.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body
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
    dispatch_read_row]
  all_goals rfl

#print axioms dispatch_read_rows_loop_body

theorem dispatch_read_rows_loop (handler : Handler) : ∀ iter sem_prefix hash state wide alpha running «at»,
    (Code.aspis_r1_cost_probe.f5w24_verify.read_rows_loop iter sem_prefix hash state wide alpha running «at»).run handler =
    aspis_r1_cost_probe.f5w24_verify.read_rows_loop (dispatch handler) iter sem_prefix hash state wide alpha running «at» := by
  intro iter sem_prefix hash state wide alpha running «at»
  unfold Code.aspis_r1_cost_probe.f5w24_verify.read_rows_loop aspis_r1_cost_probe.f5w24_verify.read_rows_loop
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
    dispatch_read_rows_loop_body]
  all_goals rfl

#print axioms dispatch_read_rows_loop

theorem dispatch_read_rows (handler : Handler) : ∀ sem_prefix hash state wide alpha,
    (Code.aspis_r1_cost_probe.f5w24_verify.read_rows sem_prefix hash state wide alpha).run handler =
    aspis_r1_cost_probe.f5w24_verify.read_rows (dispatch handler) sem_prefix hash state wide alpha := by
  intro sem_prefix hash state wide alpha
  unfold Code.aspis_r1_cost_probe.f5w24_verify.read_rows aspis_r1_cost_probe.f5w24_verify.read_rows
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
    dispatch_read_rows_loop]
  all_goals rfl

#print axioms dispatch_read_rows

theorem dispatch_read_state_f5_with_slices (handler : Handler) : ∀ «public» slices sem_prefix hash,
    (Code.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices «public» slices sem_prefix hash).run handler =
    aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices (dispatch handler) «public» slices sem_prefix hash := by
  intro «public» slices sem_prefix hash
  unfold Code.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices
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
    dispatch_read_rows]
  all_goals rfl

#print axioms dispatch_read_state_f5_with_slices

end V2.Refine
