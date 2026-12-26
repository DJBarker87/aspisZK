import HostState

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 200000

reflect_execution aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body

theorem obs_sample_ood_f_simul_loop0_loop0_body : ∀ hash pts counters draw buf block c,
    (Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body hash pts counters draw buf block c).observe =
    Observed.sample_ood_f_simul_loop0_loop0_body hash pts counters draw buf block c := by
  intro hash pts counters draw buf block c
  unfold Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body Observed.sample_ood_f_simul_loop0_loop0_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return]
  all_goals rfl

#print axioms obs_sample_ood_f_simul_loop0_loop0_body

reflect_execution aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0

theorem obs_sample_ood_f_simul_loop0_loop0 : ∀ hash buf block pts counters draw c,
    (Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 hash buf block pts counters draw c).observe =
    Observed.sample_ood_f_simul_loop0_loop0 hash buf block pts counters draw c := by
  intro hash buf block pts counters draw c
  unfold Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 Observed.sample_ood_f_simul_loop0_loop0
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_sample_ood_f_simul_loop0_loop0_body]
  all_goals rfl

#print axioms obs_sample_ood_f_simul_loop0_loop0

reflect_execution aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body

theorem obs_sample_ood_f_simul_loop0_body : ∀ hash buf block pts counters draw,
    (Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body hash buf block pts counters draw).observe =
    Observed.sample_ood_f_simul_loop0_body hash buf block pts counters draw := by
  intro hash buf block pts counters draw
  unfold Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body Observed.sample_ood_f_simul_loop0_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_sample_ood_f_simul_loop0_loop0]
  all_goals rfl

#print axioms obs_sample_ood_f_simul_loop0_body

reflect_execution aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0

theorem obs_sample_ood_f_simul_loop0 : ∀ hash buf block pts counters draw,
    (Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 hash buf block pts counters draw).observe =
    Observed.sample_ood_f_simul_loop0 hash buf block pts counters draw := by
  intro hash buf block pts counters draw
  unfold Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 Observed.sample_ood_f_simul_loop0
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_sample_ood_f_simul_loop0_body]
  all_goals rfl

#print axioms obs_sample_ood_f_simul_loop0

reflect_execution aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul

theorem obs_sample_ood_f_simul : ∀ state r27 hash,
    (Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul state r27 hash).observe =
    Observed.sample_ood_f_simul state r27 hash := by
  intro state r27 hash
  unfold Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul Observed.sample_ood_f_simul
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_sample_ood_f_simul_loop0]
  all_goals rfl

#print axioms obs_sample_ood_f_simul

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body

theorem obs_TranscriptF5_queries_loop0_body : ∀ t accepted accepted_len draws buf block state iter,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body t accepted accepted_len draws buf block state iter).observe =
    Observed.TranscriptF5_queries_loop0_body t accepted accepted_len draws buf block state iter := by
  intro t accepted accepted_len draws buf block state iter
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body Observed.TranscriptF5_queries_loop0_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return]
  all_goals rfl

#print axioms obs_TranscriptF5_queries_loop0_body

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0

theorem obs_TranscriptF5_queries_loop0 : ∀ t accepted accepted_len draws buf block state iter,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0 t accepted accepted_len draws buf block state iter).observe =
    Observed.TranscriptF5_queries_loop0 t accepted accepted_len draws buf block state iter := by
  intro t accepted accepted_len draws buf block state iter
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0 Observed.TranscriptF5_queries_loop0
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_TranscriptF5_queries_loop0_body]
  all_goals rfl

#print axioms obs_TranscriptF5_queries_loop0

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries

theorem obs_TranscriptF5_queries : ∀ self row payload,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries self row payload).observe =
    Observed.TranscriptF5_queries self row payload := by
  intro self row payload
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries Observed.TranscriptF5_queries
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_TranscriptF5_absorb,
    obs_TranscriptF5_queries_loop0]
  all_goals rfl

#print axioms obs_TranscriptF5_queries

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body

theorem obs_TranscriptF5_sample_affine_g_loop_body : ∀ t buf b0 b1 out j,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body t buf b0 b1 out j).observe =
    Observed.TranscriptF5_sample_affine_g_loop_body t buf b0 b1 out j := by
  intro t buf b0 b1 out j
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body Observed.TranscriptF5_sample_affine_g_loop_body
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return]
  all_goals rfl

#print axioms obs_TranscriptF5_sample_affine_g_loop_body

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop

theorem obs_TranscriptF5_sample_affine_g_loop : ∀ t buf b0 b1 out j,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop t buf b0 b1 out j).observe =
    Observed.TranscriptF5_sample_affine_g_loop t buf b0 b1 out j := by
  intro t buf b0 b1 out j
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop Observed.TranscriptF5_sample_affine_g_loop
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_TranscriptF5_sample_affine_g_loop_body]
  all_goals rfl

#print axioms obs_TranscriptF5_sample_affine_g_loop

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g

theorem obs_TranscriptF5_sample_affine_g : ∀ self row payload,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g self row payload).observe =
    Observed.TranscriptF5_sample_affine_g self row payload := by
  intro self row payload
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g Observed.TranscriptF5_sample_affine_g
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_TranscriptF5_absorb,
    obs_TranscriptF5_sample_affine_g_loop]
  all_goals rfl

#print axioms obs_TranscriptF5_sample_affine_g

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g

theorem obs_TranscriptF5_scalar_g : ∀ self row payload nonzero,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g self row payload nonzero).observe =
    Observed.TranscriptF5_scalar_g self row payload nonzero := by
  intro self row payload nonzero
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g Observed.TranscriptF5_scalar_g
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_TranscriptF5_absorb]
  all_goals rfl

#print axioms obs_TranscriptF5_scalar_g

reflect_execution aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new

theorem obs_TranscriptF5_new : ∀ hash semantic_state variant,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new hash semantic_state variant).observe =
    Observed.TranscriptF5_new hash semantic_state variant := by
  intro hash semantic_state variant
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new Observed.TranscriptF5_new
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return]
  all_goals rfl

#print axioms obs_TranscriptF5_new

end V2.Refine
