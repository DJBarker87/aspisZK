import DispatchState

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem dispatch_sample_ood_f_simul_loop0_loop0_body (handler : Handler) : ∀ hash pts counters draw buf block c,
    (Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body hash pts counters draw buf block c).run handler =
    aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body (dispatch handler) hash pts counters draw buf block c := by
  intro hash pts counters draw buf block c
  unfold Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body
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

#print axioms dispatch_sample_ood_f_simul_loop0_loop0_body

theorem dispatch_sample_ood_f_simul_loop0_loop0 (handler : Handler) : ∀ hash buf block pts counters draw c,
    (Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 hash buf block pts counters draw c).run handler =
    aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 (dispatch handler) hash buf block pts counters draw c := by
  intro hash buf block pts counters draw c
  unfold Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0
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
    dispatch_sample_ood_f_simul_loop0_loop0_body]
  all_goals rfl

#print axioms dispatch_sample_ood_f_simul_loop0_loop0

theorem dispatch_sample_ood_f_simul_loop0_body (handler : Handler) : ∀ hash buf block pts counters draw,
    (Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body hash buf block pts counters draw).run handler =
    aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body (dispatch handler) hash buf block pts counters draw := by
  intro hash buf block pts counters draw
  unfold Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body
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
    dispatch_sample_ood_f_simul_loop0_loop0]
  all_goals rfl

#print axioms dispatch_sample_ood_f_simul_loop0_body

theorem dispatch_sample_ood_f_simul_loop0 (handler : Handler) : ∀ hash buf block pts counters draw,
    (Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 hash buf block pts counters draw).run handler =
    aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 (dispatch handler) hash buf block pts counters draw := by
  intro hash buf block pts counters draw
  unfold Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0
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
    dispatch_sample_ood_f_simul_loop0_body]
  all_goals rfl

#print axioms dispatch_sample_ood_f_simul_loop0

theorem dispatch_sample_ood_f_simul (handler : Handler) : ∀ state r27 hash,
    (Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul state r27 hash).run handler =
    aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul (dispatch handler) state r27 hash := by
  intro state r27 hash
  unfold Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul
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
    dispatch_sample_ood_f_simul_loop0]
  all_goals rfl

#print axioms dispatch_sample_ood_f_simul

theorem dispatch_TranscriptF5_queries_loop0_body (handler : Handler) : ∀ t accepted accepted_len draws buf block state iter,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body t accepted accepted_len draws buf block state iter).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body (dispatch handler) t accepted accepted_len draws buf block state iter := by
  intro t accepted accepted_len draws buf block state iter
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body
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

#print axioms dispatch_TranscriptF5_queries_loop0_body

theorem dispatch_TranscriptF5_queries_loop0 (handler : Handler) : ∀ t accepted accepted_len draws buf block state iter,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0 t accepted accepted_len draws buf block state iter).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0 (dispatch handler) t accepted accepted_len draws buf block state iter := by
  intro t accepted accepted_len draws buf block state iter
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0 aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0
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
    dispatch_TranscriptF5_queries_loop0_body]
  all_goals rfl

#print axioms dispatch_TranscriptF5_queries_loop0

theorem dispatch_TranscriptF5_queries (handler : Handler) : ∀ self row payload,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries self row payload).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries (dispatch handler) self row payload := by
  intro self row payload
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries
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
    dispatch_TranscriptF5_absorb,
    dispatch_TranscriptF5_queries_loop0]
  all_goals rfl

#print axioms dispatch_TranscriptF5_queries

theorem dispatch_TranscriptF5_sample_affine_g_loop_body (handler : Handler) : ∀ t buf b0 b1 out j,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body t buf b0 b1 out j).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body (dispatch handler) t buf b0 b1 out j := by
  intro t buf b0 b1 out j
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body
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

#print axioms dispatch_TranscriptF5_sample_affine_g_loop_body

theorem dispatch_TranscriptF5_sample_affine_g_loop (handler : Handler) : ∀ t buf b0 b1 out j,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop t buf b0 b1 out j).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop (dispatch handler) t buf b0 b1 out j := by
  intro t buf b0 b1 out j
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop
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
    dispatch_TranscriptF5_sample_affine_g_loop_body]
  all_goals rfl

#print axioms dispatch_TranscriptF5_sample_affine_g_loop

theorem dispatch_TranscriptF5_sample_affine_g (handler : Handler) : ∀ self row payload,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g self row payload).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g (dispatch handler) self row payload := by
  intro self row payload
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g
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
    dispatch_TranscriptF5_absorb,
    dispatch_TranscriptF5_sample_affine_g_loop]
  all_goals rfl

#print axioms dispatch_TranscriptF5_sample_affine_g

theorem dispatch_TranscriptF5_scalar_g (handler : Handler) : ∀ self row payload nonzero,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g self row payload nonzero).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g (dispatch handler) self row payload nonzero := by
  intro self row payload nonzero
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g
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

#print axioms dispatch_TranscriptF5_scalar_g

theorem dispatch_TranscriptF5_new (handler : Handler) : ∀ hash semantic_state variant,
    (Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new hash semantic_state variant).run handler =
    aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new (dispatch handler) hash semantic_state variant := by
  intro hash semantic_state variant
  unfold Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new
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

#print axioms dispatch_TranscriptF5_new

end V2.Refine
