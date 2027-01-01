import nkrefine.VerifierNK
import complete9.OracleRevNK9

/-!
# V2-PIN-10 RC Step 5 Verifier & Reverse-Completeness Axiom Audit (`AuditStep5`)

Prints `#print axioms` for every FOLDPIN verifier headline (`SelectorsActiveNK`,
`VerifierBlocksNK`, `VerifierCopyNK`, `ExplicitVerifierNK`, `VerifierSourceNK`, `VerifierNK`)
and every ported `complete9` reverse-verifier headline (`RevSemanticNK9`, `RevPrepNK9`,
`RevFinalNK9`, `TopReverseNK9`, `OracleRevNK9`).
-/

-- Forward verifier refinement (FOLDPIN A+B+C)
#print axioms V2.NKRefine.SelectorsActive.selectors_active_nk_refines
#print axioms V2.NKRefine.VerifierBlocks.pin8_domain_tag_bytes
#print axioms V2.NKRefine.VerifierBlocks.cross_crate_binding_24_pin8_eq
#print axioms V2.NKRefine.VerifierBlocks.s2_inactive_groups_nk_exact
#print axioms V2.NKRefine.VerifierBlocks.accum_inactive_and_mask_f_nk_refines
#print axioms V2.NKRefine.VerifierBlocks.at_table_g_nk_refines
#print axioms V2.NKRefine.VerifierBlocks.semantic_packed_24_nk_refines
#print axioms V2.NKRefine.VerifierCopy.evaluate_pair_with_selectors_24_nk_refines
#print axioms V2.NKRefine.VerifierCopy.terminal_f5w24_nk_refines
#print axioms V2.NKRefine.ObservedNK.back_read_state_f5_with_slices_nk
#print axioms V2.NKRefine.ObservedNK.back_verify_unobserved_with_slices_nk
#print axioms V2.NKRefine.ObservedNK.returns_verify_nk
#print axioms V2.NKRefine.VerifierSource.source_log_nk
#print axioms V2.NKRefine.Verifier.cube_evaluate_folded_nk_eq
#print axioms V2.NKRefine.Verifier.supertrace_coins_nk
#print axioms V2.NKRefine.Verifier.emitted_accepts_nk
#print axioms V2.NKRefine.Verifier.emitted_accepts_nk_library4
#print axioms V2.NKRefine.Verifier.verifier_pin8_accepts_implies_acceptsNK
#print axioms V2.NKRefine.Verifier.verifier_pin8_extracts_nk

-- Reverse verifier completeness (ported complete9)
#print axioms V2.Complete9.RevNK.evaluate_pair_with_selectors_24_nk_total
#print axioms V2.Complete9.RevNK.terminal_f5w24_nk_total
#print axioms V2.Complete9.RevNK.read_state_f5_with_slices_nk_rev
#print axioms V2.Complete9.RevNK.sample_ood_f_simul_nk_rev
#print axioms V2.Complete9.RevNK.queries_nk_rev
#print axioms V2.Complete9.RevNK.from_proof_with_slices_nk_rev
#print axioms V2.Complete9.RevNK.final_sumcheck_checks_f5_nk_rev_v2
#print axioms V2.Complete9.RevNK.merged_merkle_nk_rev
#print axioms V2.Complete9.RevNK.stages_suffice_nk
#print axioms V2.Complete9.RevNK.verifier_ok_of_wire_nk
#print axioms V2.Complete9.OracleRevNK.verifier_ok_of_wire_nk_oracle
