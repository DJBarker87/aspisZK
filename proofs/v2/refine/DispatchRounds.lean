import Dispatch

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem dispatch_TranscriptF5_absorb (handler : Handler) : ∀ self row payload,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb self row payload).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb (dispatch handler) self row payload := by
  intro self row payload
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb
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

#print axioms dispatch_TranscriptF5_absorb

theorem dispatch_TranscriptF5_block (handler : Handler) : ∀ self row payload,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block self row payload).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block (dispatch handler) self row payload := by
  intro self row payload
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block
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
    dispatch_TranscriptF5_absorb]
  all_goals rfl

#print axioms dispatch_TranscriptF5_block

theorem dispatch_TranscriptF5_scalar_f (handler : Handler) : ∀ self row payload nonzero,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f self row payload nonzero).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f (dispatch handler) self row payload nonzero := by
  intro self row payload nonzero
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f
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
    dispatch_TranscriptF5_block]
  all_goals rfl

#print axioms dispatch_TranscriptF5_scalar_f

theorem dispatch_final_rounds_g_loop_body (handler : Handler) : ∀ certificate iter t current r,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body certificate iter t current r).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body (dispatch handler) certificate iter t current r := by
  intro certificate iter t current r
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body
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
    dispatch_TranscriptF5_scalar_f]
  all_goals rfl

#print axioms dispatch_final_rounds_g_loop_body

theorem dispatch_final_rounds_g_loop (handler : Handler) : ∀ iter t certificate current r,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop iter t certificate current r).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop (dispatch handler) iter t certificate current r := by
  intro iter t certificate current r
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop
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
    dispatch_final_rounds_g_loop_body]
  all_goals rfl

#print axioms dispatch_final_rounds_g_loop

theorem dispatch_final_rounds_g (handler : Handler) : ∀ t certificate start,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g t certificate start).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g (dispatch handler) t certificate start := by
  intro t certificate start
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g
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
    dispatch_final_rounds_g_loop]
  all_goals rfl

#print axioms dispatch_final_rounds_g

theorem dispatch_TranscriptF5_resume (handler : Handler) : ∀ hash state,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume hash state).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume (dispatch handler) hash state := by
  intro hash state
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume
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

#print axioms dispatch_TranscriptF5_resume

theorem dispatch_final_sumcheck_checks_f5 (handler : Handler) : ∀ p final_message claim rhs2 geo certificate hash powers,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5 p final_message claim rhs2 geo certificate hash powers).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5 (dispatch handler) p final_message claim rhs2 geo certificate hash powers := by
  intro p final_message claim rhs2 geo certificate hash powers
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5 aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5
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
    dispatch_TranscriptF5_resume,
    dispatch_TranscriptF5_scalar_f,
    dispatch_final_rounds_g]
  all_goals rfl

#print axioms dispatch_final_sumcheck_checks_f5

end V2.Refine
