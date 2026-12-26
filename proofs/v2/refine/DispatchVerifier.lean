import DispatchSampler

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem dispatch_PreparedF5W24_from_proof_with_slices (handler : Handler) : ∀ «public» slices proof hash g,
    (Code.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices «public» slices proof hash g).run handler =
    aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices (dispatch handler) «public» slices proof hash g := by
  intro «public» slices proof hash g
  unfold Code.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices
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
    dispatch_read_state_f5_with_slices,
    dispatch_sample_ood_f_simul,
    dispatch_TranscriptF5_new,
    dispatch_TranscriptF5_sample_affine_g,
    dispatch_TranscriptF5_scalar_f,
    dispatch_TranscriptF5_scalar_g,
    dispatch_TranscriptF5_queries]
  all_goals rfl

#print axioms dispatch_PreparedF5W24_from_proof_with_slices

theorem dispatch_verify_unobserved_with_slices (handler : Handler) : ∀ «public» slices proof hash,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices «public» slices proof hash).run handler =
    aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices (dispatch handler) «public» slices proof hash := by
  intro «public» slices proof hash
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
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
    dispatch_PreparedF5W24_from_proof_with_slices,
    dispatch_final_sumcheck_checks_f5,
    dispatch_merged_merkle_f5]
  all_goals rfl

#print axioms dispatch_verify_unobserved_with_slices

end V2.Refine
