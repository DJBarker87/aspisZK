import AspisHonestAcceptedRun
import AspisHonestAcceptedWitnessData
import AspisHonestBoundaryAssembly
import AspisHonestDecisionAssembly
import AspisHonestDerivedReadRun
import AspisHonestFibreTransport
import AspisHonestFinalPairs
import AspisHonestFinalPartAssembly
import AspisHonestRestoredBoundaries
import AspisHonestRestoredFinalChecks
import AspisHonestRestoredFoldChecks
import AspisHonestRestoredFunctionals
import AspisHonestSelectedPacked
import AspisHonestSemanticEquations
import AspisHonestSemanticTerminal
import AspisHonestTowerOperations
import AspisHonestVerifyAssembly
import AspisHonestWitnessEquations
import AspisHonestWitnessPayloads
import AspisHonestWitnessReadRun
import AspisHonestWordPacking

/-! Imported statement and axiom audit for Round 32. -/
set_option autoImplicit false

#check @AspisRefine.HonestAcceptedRun.accepted
#print axioms AspisRefine.HonestAcceptedRun.accepted
#check @AspisRefine.HonestAcceptedRun.model_accepted_run
#print axioms AspisRefine.HonestAcceptedRun.model_accepted_run
#check @AspisRefine.HonestAcceptedWitnessData.semantic_eq
#print axioms AspisRefine.HonestAcceptedWitnessData.semantic_eq
#check @AspisRefine.HonestAcceptedWitnessData.opening_eq
#print axioms AspisRefine.HonestAcceptedWitnessData.opening_eq
#check @AspisRefine.HonestBoundaryAssembly.same_payload
#print axioms AspisRefine.HonestBoundaryAssembly.same_payload
#check @AspisRefine.HonestBoundaryAssembly.of_pairing
#print axioms AspisRefine.HonestBoundaryAssembly.of_pairing
#check @AspisRefine.HonestDecisionAssembly.typed_take
#print axioms AspisRefine.HonestDecisionAssembly.typed_take
#check @AspisRefine.HonestDecisionAssembly.aligned_schedule
#print axioms AspisRefine.HonestDecisionAssembly.aligned_schedule
#check @AspisRefine.HonestDecisionAssembly.typed_claims_entry
#print axioms AspisRefine.HonestDecisionAssembly.typed_claims_entry
#check @AspisRefine.HonestDecisionAssembly.typed_payload_entry
#print axioms AspisRefine.HonestDecisionAssembly.typed_payload_entry
#check @AspisRefine.HonestDecisionAssembly.fields_queries
#print axioms AspisRefine.HonestDecisionAssembly.fields_queries
#check @AspisRefine.HonestDecisionAssembly.fields_rho_zero
#print axioms AspisRefine.HonestDecisionAssembly.fields_rho_zero
#check @AspisRefine.HonestDecisionAssembly.forward
#print axioms AspisRefine.HonestDecisionAssembly.forward
#check @AspisRefine.HonestDerivedReadRun.constructed
#print axioms AspisRefine.HonestDerivedReadRun.constructed
#check @AspisRefine.HonestFibreTransport.first
#print axioms AspisRefine.HonestFibreTransport.first
#check @AspisRefine.HonestFibreTransport.batched
#print axioms AspisRefine.HonestFibreTransport.batched
#check @AspisRefine.HonestFibreTransport.second
#print axioms AspisRefine.HonestFibreTransport.second
#check @AspisRefine.HonestFinalPairs.rounds_length
#print axioms AspisRefine.HonestFinalPairs.rounds_length
#check @AspisRefine.HonestFinalPairs.rounds_congr
#print axioms AspisRefine.HonestFinalPairs.rounds_congr
#check @AspisRefine.HonestFinalPairs.rounds_of_functionals
#print axioms AspisRefine.HonestFinalPairs.rounds_of_functionals
#check @AspisRefine.HonestFinalPairs.rounds_agree
#print axioms AspisRefine.HonestFinalPairs.rounds_agree
#check @AspisRefine.HonestFinalPairs.challenges
#print axioms AspisRefine.HonestFinalPairs.challenges
#check @AspisRefine.HonestFinalPairs.challenge_at
#print axioms AspisRefine.HonestFinalPairs.challenge_at
#check @AspisRefine.HonestFinalPartAssembly.certificate_entry
#print axioms AspisRefine.HonestFinalPartAssembly.certificate_entry
#check @AspisRefine.HonestFinalPartAssembly.of_pairs
#print axioms AspisRefine.HonestFinalPartAssembly.of_pairs
#check @AspisRefine.HonestRestoredBoundaries.boundaries
#print axioms AspisRefine.HonestRestoredBoundaries.boundaries
#check @AspisRefine.HonestRestoredBoundaries.restored
#print axioms AspisRefine.HonestRestoredBoundaries.restored
#check @AspisRefine.HonestRestoredFinalChecks.pairing_of_functionals
#print axioms AspisRefine.HonestRestoredFinalChecks.pairing_of_functionals
#check @AspisRefine.HonestRestoredFinalChecks.pairing
#print axioms AspisRefine.HonestRestoredFinalChecks.pairing
#check @AspisRefine.HonestRestoredFinalChecks.final_check
#print axioms AspisRefine.HonestRestoredFinalChecks.final_check
#check @AspisRefine.HonestRestoredFoldChecks.word_fibre
#print axioms AspisRefine.HonestRestoredFoldChecks.word_fibre
#check @AspisRefine.HonestRestoredFoldChecks.match_first
#print axioms AspisRefine.HonestRestoredFoldChecks.match_first
#check @AspisRefine.HonestRestoredFoldChecks.second_of_fibres
#print axioms AspisRefine.HonestRestoredFoldChecks.second_of_fibres
#check @AspisRefine.HonestRestoredFoldChecks.match_second
#print axioms AspisRefine.HonestRestoredFoldChecks.match_second
#check @AspisRefine.HonestRestoredFoldChecks.first_batch
#print axioms AspisRefine.HonestRestoredFoldChecks.first_batch
#check @AspisRefine.HonestRestoredFunctionals.zeroCS_values
#print axioms AspisRefine.HonestRestoredFunctionals.zeroCS_values
#check @AspisRefine.HonestRestoredFunctionals.semantic_values
#print axioms AspisRefine.HonestRestoredFunctionals.semantic_values
#check @AspisRefine.HonestRestoredFunctionals.view_functionals
#print axioms AspisRefine.HonestRestoredFunctionals.view_functionals
#check @AspisRefine.HonestSelectedPacked.position_sound
#print axioms AspisRefine.HonestSelectedPacked.position_sound
#check @AspisRefine.HonestSelectedPacked.opening
#print axioms AspisRefine.HonestSelectedPacked.opening
#check @AspisRefine.HonestSelectedPacked.packed0
#print axioms AspisRefine.HonestSelectedPacked.packed0
#check @AspisRefine.HonestSelectedPacked.packed1
#print axioms AspisRefine.HonestSelectedPacked.packed1
#check @AspisRefine.HonestSelectedPacked.packed2
#print axioms AspisRefine.HonestSelectedPacked.packed2
#check @AspisRefine.HonestSemanticEquations.equations
#print axioms AspisRefine.HonestSemanticEquations.equations
#check @AspisRefine.HonestSemanticEquations.endpoint_of_read
#print axioms AspisRefine.HonestSemanticEquations.endpoint_of_read
#check @AspisRefine.HonestSemanticEquations.restored
#print axioms AspisRefine.HonestSemanticEquations.restored
#check @AspisRefine.HonestSemanticTerminal.getD_zeros
#print axioms AspisRefine.HonestSemanticTerminal.getD_zeros
#check @AspisRefine.HonestSemanticTerminal.alpha_zero
#print axioms AspisRefine.HonestSemanticTerminal.alpha_zero
#check @AspisRefine.HonestSemanticTerminal.rows_read
#print axioms AspisRefine.HonestSemanticTerminal.rows_read
#check @AspisRefine.HonestSemanticTerminal.point_claims
#print axioms AspisRefine.HonestSemanticTerminal.point_claims
#check @AspisRefine.HonestSemanticTerminal.extra_claims
#print axioms AspisRefine.HonestSemanticTerminal.extra_claims
#check @AspisRefine.HonestSemanticTerminal.terminal
#print axioms AspisRefine.HonestSemanticTerminal.terminal
#check @AspisRefine.HonestTowerOperations.field_mul
#print axioms AspisRefine.HonestTowerOperations.field_mul
#check @AspisRefine.HonestTowerOperations.wide_mul
#print axioms AspisRefine.HonestTowerOperations.wide_mul
#check @AspisRefine.HonestVerifyAssembly.verify
#print axioms AspisRefine.HonestVerifyAssembly.verify
#check @AspisRefine.HonestWitnessEquations.boundaries
#print axioms AspisRefine.HonestWitnessEquations.boundaries
#check @AspisRefine.HonestWitnessEquations.first_batch
#print axioms AspisRefine.HonestWitnessEquations.first_batch
#check @AspisRefine.HonestWitnessEquations.final_check
#print axioms AspisRefine.HonestWitnessEquations.final_check
#check @AspisRefine.HonestWitnessEquations.semantic
#print axioms AspisRefine.HonestWitnessEquations.semantic
#check @AspisRefine.HonestWitnessPayloads.set_serialized
#print axioms AspisRefine.HonestWitnessPayloads.set_serialized
#check @AspisRefine.HonestWitnessPayloads.semantic_root
#print axioms AspisRefine.HonestWitnessPayloads.semantic_root
#check @AspisRefine.HonestWitnessPayloads.folded_root
#print axioms AspisRefine.HonestWitnessPayloads.folded_root
#check @AspisRefine.HonestWitnessReadRun.constructed
#print axioms AspisRefine.HonestWitnessReadRun.constructed
#check @AspisRefine.HonestWordPacking.initialIndex_child
#print axioms AspisRefine.HonestWordPacking.initialIndex_child
#check @AspisRefine.HonestWordPacking.finalIndex_child
#print axioms AspisRefine.HonestWordPacking.finalIndex_child
#check @AspisRefine.HonestWordPacking.leaf_child
#print axioms AspisRefine.HonestWordPacking.leaf_child
#check @AspisRefine.HonestWordPacking.slot_child
#print axioms AspisRefine.HonestWordPacking.slot_child
#check @AspisRefine.HonestWordPacking.position_exists
#print axioms AspisRefine.HonestWordPacking.position_exists
#check @AspisRefine.HonestWordPacking.final_leaf_child
#print axioms AspisRefine.HonestWordPacking.final_leaf_child
#check @AspisRefine.HonestWordPacking.final_slot_child
#print axioms AspisRefine.HonestWordPacking.final_slot_child
#check @AspisRefine.HonestWordPacking.c1_fibre
#print axioms AspisRefine.HonestWordPacking.c1_fibre
#check @AspisRefine.HonestWordPacking.c2_fibre
#print axioms AspisRefine.HonestWordPacking.c2_fibre
#check @AspisRefine.HonestWordPacking.folded_fibre
#print axioms AspisRefine.HonestWordPacking.folded_fibre
#check @AspisRefine.HonestWordPacking.word_fibre
#print axioms AspisRefine.HonestWordPacking.word_fibre
#check @AspisRefine.HonestWordPacking.folded_query
#print axioms AspisRefine.HonestWordPacking.folded_query
