import PlanLaws

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 200000

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb

theorem obs_TranscriptF5_absorb : ∀ self row payload,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb self row payload).observe =
    Observed.TranscriptF5_absorb self row payload := by
  intro self row payload
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb Observed.TranscriptF5_absorb
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return]
  all_goals rfl

#print axioms obs_TranscriptF5_absorb

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block

theorem obs_TranscriptF5_block : ∀ self row payload,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block self row payload).observe =
    Observed.TranscriptF5_block self row payload := by
  intro self row payload
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block Observed.TranscriptF5_block
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_TranscriptF5_absorb]
  all_goals rfl

#print axioms obs_TranscriptF5_block

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f

theorem obs_TranscriptF5_scalar_f : ∀ self row payload nonzero,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f self row payload nonzero).observe =
    Observed.TranscriptF5_scalar_f self row payload nonzero := by
  intro self row payload nonzero
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f Observed.TranscriptF5_scalar_f
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_TranscriptF5_block]
  all_goals rfl

#print axioms obs_TranscriptF5_scalar_f

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body

theorem obs_final_rounds_g_loop_body : ∀ certificate iter t current r,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body certificate iter t current r).observe =
    Observed.final_rounds_g_loop_body certificate iter t current r := by
  intro certificate iter t current r
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body Observed.final_rounds_g_loop_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_TranscriptF5_scalar_f]
  all_goals rfl

#print axioms obs_final_rounds_g_loop_body

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop

theorem obs_final_rounds_g_loop : ∀ iter t certificate current r,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop iter t certificate current r).observe =
    Observed.final_rounds_g_loop iter t certificate current r := by
  intro iter t certificate current r
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop Observed.final_rounds_g_loop
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_final_rounds_g_loop_body]
  all_goals rfl

#print axioms obs_final_rounds_g_loop

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g

theorem obs_final_rounds_g : ∀ t certificate start,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g t certificate start).observe =
    Observed.final_rounds_g t certificate start := by
  intro t certificate start
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g Observed.final_rounds_g
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_final_rounds_g_loop]
  all_goals rfl

#print axioms obs_final_rounds_g

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume

theorem obs_TranscriptF5_resume : ∀ hash state,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume hash state).observe =
    Observed.TranscriptF5_resume hash state := by
  intro hash state
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume Observed.TranscriptF5_resume
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return]
  all_goals rfl

#print axioms obs_TranscriptF5_resume

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5

theorem obs_final_sumcheck_checks_f5 : ∀ p final_message claim rhs2 geo certificate hash powers,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5 p final_message claim rhs2 geo certificate hash powers).observe =
    Observed.final_sumcheck_checks_f5 p final_message claim rhs2 geo certificate hash powers := by
  intro p final_message claim rhs2 geo certificate hash powers
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5 Observed.final_sumcheck_checks_f5
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_TranscriptF5_resume,
    obs_TranscriptF5_scalar_f,
    obs_final_rounds_g]
  all_goals rfl

#print axioms obs_final_sumcheck_checks_f5

end V2.Refine
