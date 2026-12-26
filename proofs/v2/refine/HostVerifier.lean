import HostSampler

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 200000

reflect_execution aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices

theorem obs_PreparedF5W24_from_proof_with_slices : ∀ «public» slices proof hash g,
    (Code.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices «public» slices proof hash g).observe =
    Observed.PreparedF5W24_from_proof_with_slices «public» slices proof hash g := by
  intro «public» slices proof hash g
  unfold Code.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24.from_proof_with_slices Observed.PreparedF5W24_from_proof_with_slices
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_read_state_f5_with_slices,
    obs_sample_ood_f_simul,
    obs_TranscriptF5_new,
    obs_TranscriptF5_sample_affine_g,
    obs_TranscriptF5_scalar_f,
    obs_TranscriptF5_scalar_g,
    obs_TranscriptF5_queries]
  all_goals rfl

#print axioms obs_PreparedF5W24_from_proof_with_slices

reflect_execution aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices

theorem obs_verify_unobserved_with_slices : ∀ «public» slices proof hash,
    (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices «public» slices proof hash).observe =
    Observed.verify_unobserved_with_slices «public» slices proof hash := by
  intro «public» slices proof hash
  unfold Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices Observed.verify_unobserved_with_slices
  expandBranches
  all_goals simp only [Program.observe, observe_if, observe_dite, observe_option, observe_result,
    observe_branch, observe_tuple, erase_tuple, Aeneas.Std.uncurry, eq_rec_constant,
    askInto, askDigest, plan_if, plan_assoc, plan_ok, plan_return,
    obs_PreparedF5W24_from_proof_with_slices,
    obs_final_sumcheck_checks_f5,
    obs_merged_merkle_f5]
  all_goals rfl

#print axioms obs_verify_unobserved_with_slices

end V2.Refine
