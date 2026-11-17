import AspisHonestOpeningClaims
import AspisHonestOpeningRows
import AspisHonestOpeningFolds
import AspisHonestSecondFold
import AspisHonestOpeningMatches
import AspisHonestOpeningAlpha
import AspisHonestFinalSumcheck
import AspisHonestOpeningFinalChecks
import AspisHonestOpeningConstruction
import AspisHonestMerkleTree

/-! Round 27 statement and axioms audit; no new theorem. -/
set_option pp.universes true
#check @AspisRefine.HonestOpeningClaims.lowDot_read
#print axioms AspisRefine.HonestOpeningClaims.lowDot_read
#check @AspisRefine.HonestOpeningClaims.value_read
#print axioms AspisRefine.HonestOpeningClaims.value_read
#check @AspisRefine.HonestOpeningClaims.point_read
#print axioms AspisRefine.HonestOpeningClaims.point_read
#check @AspisRefine.HonestOpeningClaims.extra_read
#print axioms AspisRefine.HonestOpeningClaims.extra_read
#check @AspisRefine.HonestOpeningClaims.Y_read
#print axioms AspisRefine.HonestOpeningClaims.Y_read
#check @AspisRefine.HonestOpeningClaims.functional_claim
#print axioms AspisRefine.HonestOpeningClaims.functional_claim
#check @AspisRefine.HonestOpeningClaims.claimed_dot
#print axioms AspisRefine.HonestOpeningClaims.claimed_dot
#check @AspisRefine.HonestOpeningRows.getD_mem
#print axioms AspisRefine.HonestOpeningRows.getD_mem
#check @AspisRefine.HonestOpeningRows.carry_mem
#print axioms AspisRefine.HonestOpeningRows.carry_mem
#check @AspisRefine.HonestOpeningRows.points_mem
#print axioms AspisRefine.HonestOpeningRows.points_mem
#check @AspisRefine.HonestOpeningRows.tensor_mem
#print axioms AspisRefine.HonestOpeningRows.tensor_mem
#check @AspisRefine.HonestOpeningRows.rawRows_mem
#print axioms AspisRefine.HonestOpeningRows.rawRows_mem
#check @AspisRefine.HonestOpeningRows.doubled_mem
#print axioms AspisRefine.HonestOpeningRows.doubled_mem
#check @AspisRefine.HonestOpeningRows.natural_mem
#print axioms AspisRefine.HonestOpeningRows.natural_mem
#check @AspisRefine.HonestOpeningRows.circle_mem
#print axioms AspisRefine.HonestOpeningRows.circle_mem
#check @AspisRefine.HonestOpeningRows.embed_coords
#print axioms AspisRefine.HonestOpeningRows.embed_coords
#check @AspisRefine.HonestOpeningRows.sampler_coords
#print axioms AspisRefine.HonestOpeningRows.sampler_coords
#check @AspisRefine.HonestOpeningRows.circles_coords
#print axioms AspisRefine.HonestOpeningRows.circles_coords
#check @AspisRefine.HonestOpeningRows.selected_mem
#print axioms AspisRefine.HonestOpeningRows.selected_mem
#check @AspisRefine.HonestOpeningRows.functionals_read
#print axioms AspisRefine.HonestOpeningRows.functionals_read
#check @AspisRefine.HonestOpeningFolds.coefficients_boundary
#print axioms AspisRefine.HonestOpeningFolds.coefficients_boundary
#check @AspisRefine.HonestOpeningFolds.polynomial_read
#print axioms AspisRefine.HonestOpeningFolds.polynomial_read
#check @AspisRefine.HonestOpeningFolds.first_read
#print axioms AspisRefine.HonestOpeningFolds.first_read
#check @AspisRefine.HonestOpeningFolds.second_read
#print axioms AspisRefine.HonestOpeningFolds.second_read
#check @AspisRefine.HonestOpeningFolds.two_round_identities
#print axioms AspisRefine.HonestOpeningFolds.two_round_identities
#check @AspisRefine.HonestOpeningFolds.coefficient_checks
#print axioms AspisRefine.HonestOpeningFolds.coefficient_checks
#check @AspisRefine.HonestOpeningFolds.first_fold
#print axioms AspisRefine.HonestOpeningFolds.first_fold
#check @AspisRefine.HonestSecondFold.secondEncoderLinear_eq_eval
#print axioms AspisRefine.HonestSecondFold.secondEncoderLinear_eq_eval
#check @AspisRefine.HonestSecondFold.exactFinal_join_radix4
#print axioms AspisRefine.HonestSecondFold.exactFinal_join_radix4
#check @AspisRefine.HonestSecondFold.encoded_channels
#print axioms AspisRefine.HonestSecondFold.encoded_channels
#check @AspisRefine.HonestSecondFold.fold_encoded
#print axioms AspisRefine.HonestSecondFold.fold_encoded
#check @AspisRefine.HonestOpeningMatches.batched_encoded
#print axioms AspisRefine.HonestOpeningMatches.batched_encoded
#check @AspisRefine.HonestOpeningMatches.second_matching
#print axioms AspisRefine.HonestOpeningMatches.second_matching
#check @AspisRefine.HonestOpeningMatches.match_first
#print axioms AspisRefine.HonestOpeningMatches.match_first
#check @AspisRefine.HonestOpeningMatches.match_second
#print axioms AspisRefine.HonestOpeningMatches.match_second
#check @AspisRefine.HonestOpeningMatches.pairing
#print axioms AspisRefine.HonestOpeningMatches.pairing
#check @AspisRefine.HonestOpeningAlpha.alpha_ofFn
#print axioms AspisRefine.HonestOpeningAlpha.alpha_ofFn
#check @AspisRefine.HonestOpeningAlpha.low_alpha
#print axioms AspisRefine.HonestOpeningAlpha.low_alpha
#check @AspisRefine.HonestOpeningAlpha.actual_alpha
#print axioms AspisRefine.HonestOpeningAlpha.actual_alpha
#check @AspisRefine.HonestOpeningAlpha.functionals_actual
#print axioms AspisRefine.HonestOpeningAlpha.functionals_actual
#check @AspisRefine.HonestFinalSumcheck.quadratic_reconstruct
#print axioms AspisRefine.HonestFinalSumcheck.quadratic_reconstruct
#check @AspisRefine.HonestFinalSumcheck.rounds_length
#print axioms AspisRefine.HonestFinalSumcheck.rounds_length
#check @AspisRefine.HonestFinalSumcheck.challenges_read
#print axioms AspisRefine.HonestFinalSumcheck.challenges_read
#check @AspisRefine.HonestFinalSumcheck.honest_final
#print axioms AspisRefine.HonestFinalSumcheck.honest_final
#check @AspisRefine.HonestOpeningFinalChecks.first_batch_of_matching
#print axioms AspisRefine.HonestOpeningFinalChecks.first_batch_of_matching
#check @AspisRefine.HonestOpeningFinalChecks.query_claim_of_matching
#print axioms AspisRefine.HonestOpeningFinalChecks.query_claim_of_matching
#check @AspisRefine.HonestOpeningFinalChecks.initial_sum
#print axioms AspisRefine.HonestOpeningFinalChecks.initial_sum
#check @AspisRefine.HonestOpeningFinalChecks.rounds6_length
#print axioms AspisRefine.HonestOpeningFinalChecks.rounds6_length
#check @AspisRefine.HonestOpeningFinalChecks.true_sums_final
#print axioms AspisRefine.HonestOpeningFinalChecks.true_sums_final
#check @AspisRefine.HonestOpeningFinalChecks.actual_claims_final
#print axioms AspisRefine.HonestOpeningFinalChecks.actual_claims_final
#check @AspisRefine.HonestOpeningFinalChecks.constructed_checks
#print axioms AspisRefine.HonestOpeningFinalChecks.constructed_checks
#check @AspisRefine.HonestOpeningConstruction.tuple_read
#print axioms AspisRefine.HonestOpeningConstruction.tuple_read
#check @AspisRefine.HonestOpeningConstruction.word_read
#print axioms AspisRefine.HonestOpeningConstruction.word_read
#check @AspisRefine.HonestOpeningConstruction.point_functional
#print axioms AspisRefine.HonestOpeningConstruction.point_functional
#check @AspisRefine.HonestOpeningConstruction.extra_functional
#print axioms AspisRefine.HonestOpeningConstruction.extra_functional
#check @AspisRefine.HonestOpeningConstruction.honest_claims
#print axioms AspisRefine.HonestOpeningConstruction.honest_claims
#check @AspisRefine.HonestOpeningConstruction.honest_point_claims
#print axioms AspisRefine.HonestOpeningConstruction.honest_point_claims
#check @AspisRefine.HonestOpeningConstruction.honest_extra_claims
#print axioms AspisRefine.HonestOpeningConstruction.honest_extra_claims
#check @AspisRefine.HonestOpeningConstruction.honest_pairing
#print axioms AspisRefine.HonestOpeningConstruction.honest_pairing
#check @AspisRefine.HonestOpeningConstruction.selected_claims
#print axioms AspisRefine.HonestOpeningConstruction.selected_claims
#check @AspisRefine.HonestOpeningConstruction.honest_fold_joins
#print axioms AspisRefine.HonestOpeningConstruction.honest_fold_joins
#check @AspisRefine.HonestOpeningConstruction.honest_final_checks
#print axioms AspisRefine.HonestOpeningConstruction.honest_final_checks
#check @AspisRefine.HonestOpeningConstruction.honest_opening_rows_read
#print axioms AspisRefine.HonestOpeningConstruction.honest_opening_rows_read
#check @AspisRefine.HonestMerkleTree.fromLeaves_read
#print axioms AspisRefine.HonestMerkleTree.fromLeaves_read
#check @AspisRefine.HonestMerkleTree.fold_append
#print axioms AspisRefine.HonestMerkleTree.fold_append
#check @AspisRefine.HonestMerkleTree.path_root
#print axioms AspisRefine.HonestMerkleTree.path_root
#check @AspisRefine.HonestMerkleTree.slots_length
#print axioms AspisRefine.HonestMerkleTree.slots_length
#check @AspisRefine.HonestMerkleTree.honest_program
#print axioms AspisRefine.HonestMerkleTree.honest_program
#check @AspisRefine.HonestMerkleTree.depth18_program
#print axioms AspisRefine.HonestMerkleTree.depth18_program
