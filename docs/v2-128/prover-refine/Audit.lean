import Assumptions
import NonVacuity

/-! ## Master `#print axioms` audit for `docs/v2-128/prover-refine/`

Imports every prover-refinement module (Parts 1–4, pure FIPS 180-4 SHA-256 reference,
A1–A5 status theorems, and non-vacuity instances on real V2-PIN-1 withdrawal data) and
audits `#print axioms` for every headline theorem.
-/

-- Part 1: Ordinary samplers & uniform 2-try mask rejection sampler
#print axioms V2.ProverRefine.ordinary_sample_f_refines
#print axioms V2.ProverRefine.ordinary_sample_g_refines
#print axioms V2.ProverRefine.uniform_f_limit_eq
#print axioms V2.ProverRefine.try_sample_f_uniform_refines
#print axioms V2.ProverRefine.sample_f_uniform_row_refines
#print axioms V2.ProverRefine.derive_f5_column_refines
#print axioms V2.ProverRefine.derive_f5_column_fails

-- Part 1: Seed derivation, context encoding, attempt binding, leaf salts
#print axioms V2.ProverRefine.context_encode_refines
#print axioms V2.ProverRefine.fixture_secret_refines
#print axioms V2.ProverRefine.attempt_binding_refines
#print axioms V2.ProverRefine.derive_salt_seed_refines
#print axioms V2.ProverRefine.salt_at_refines
#print axioms V2.ProverRefine.salt_into_refines
#print axioms V2.ProverRefine.salt_at_eq_salt_into
#print axioms V2.ProverRefine.derive_leaf_salt_refines

-- Part 1: Free base cells & TRACE-NOISE draw
#print axioms V2.ProverRefine.is_free_base_cell_24_refines
#print axioms V2.ProverRefine.is_free_base_cell_24_balance_row
#print axioms V2.ProverRefine.trace_noise_draw_matches_baseWord
#print axioms V2.ProverRefine.trace_noise_draw_double_reject_continues

-- Part 2: Retry schedule, nonce/attempt handling, abort behavior
#print axioms V2.ProverRefine.max_attempts_eq
#print axioms V2.ProverRefine.retryDomain_eq
#print axioms V2.ProverRefine.attemptSeed_matches_derivation
#print axioms V2.ProverRefine.retryScheduleSpec_all_rejected
#print axioms V2.ProverRefine.retryScheduleSpec_first_ok
#print axioms V2.ProverRefine.retryScheduleSpec_fatal_abort
#print axioms V2.ProverRefine.retry_schedule_loop_refines
#print axioms V2.ProverRefine.prove_f5w24_with_master_seed_rejects_non_s2
#print axioms V2.ProverRefine.prove_f5w24_with_master_seed_refines
#print axioms V2.ProverRefine.prove_f5w24_with_ranks_entropy_failure
#print axioms V2.ProverRefine.prove_f5w24_with_ranks_delegates
#print axioms V2.ProverRefine.in_memory_nonce_store_accepts_any_fresh_pair

-- Part 3: Prover-side transcript order & record framing
#print axioms V2.ProverRefine.transcriptP3Domain_eq
#print axioms V2.ProverRefine.transcript_new_refines
#print axioms V2.ProverRefine.transcript_absorb_refines
#print axioms V2.ProverRefine.transcript_block_refines
#print axioms V2.ProverRefine.transcript_scalar_f_refines
#print axioms V2.ProverRefine.transcript_scalar_g_refines
#print axioms V2.ProverRefine.encode_record_f5_refines
#print axioms V2.ProverRefine.commit_helpers_absorb_sample_refines
#print axioms V2.ProverRefine.sample_ood_attempt_hash_refines
#print axioms V2.ProverRefine.sample_ood_finalize_hash_refines

-- Part 3: Prover-side Merkle recomputation, fast/scalar equivalence, LogUp poles
#print axioms V2.ProverRefine.private_leaf_hash_refines
#print axioms V2.ProverRefine.reduce_binary_level_inplace_refines
#print axioms V2.ProverRefine.reduce_subtree_root_fast_eq_scalar
#print axioms V2.ProverRefine.from_top_leaves_scalar_step_refines
#print axioms V2.ProverRefine.multiproof_recomputed_root_mismatch_skips
#print axioms V2.ProverRefine.quintic_ne_zero_self
#print axioms V2.ProverRefine.copy_helper_double_pole_skips

-- Part 4: Privacy modelling assumptions A1–A5
#print axioms V2.ProverRefine.A1_surface_and_entropy_reduced
#print axioms V2.ProverRefine.A2_trace_noise_window_reduced
#print axioms V2.ProverRefine.A3_retry_derivation_reduced
#print axioms V2.ProverRefine.A4_nonce_store_reduced
#print axioms V2.ProverRefine.A5_oracle_merkle_poles_reduced

-- Part 4: Kernel-verified FIPS 180-4 SHA-256 & real-V2 non-vacuity instances
#print axioms V2.ProverRefine.Sha256.hashBytes_nist_empty
#print axioms V2.ProverRefine.Sha256.hashBytes_nist_abc
#print axioms V2.ProverRefine.sha256Real_v2WithdrawalHeader64
#print axioms V2.ProverRefine.sha256Real_v2TraceNoiseKey0
#print axioms V2.ProverRefine.nv_ordinary_samplers
#print axioms V2.ProverRefine.nv_mask_samplers
#print axioms V2.ProverRefine.nv_seed_derivation_and_salts
#print axioms V2.ProverRefine.nv_trace_noise_free_and_draw
#print axioms V2.ProverRefine.nv_retry_schedule_and_nonce_store
#print axioms V2.ProverRefine.nv_transcript_nonempty_history
#print axioms V2.ProverRefine.nv_merkle_and_assumptions
