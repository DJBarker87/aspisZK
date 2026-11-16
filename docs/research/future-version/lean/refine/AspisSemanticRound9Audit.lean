import AspisSemanticPackedLane
import AspisSemanticTerminalModel
import AspisSemanticVerifiedCarried
import AspisDigFactReaders
import AspisDigRelationInputs

/-! Focused round-nine closure audit. EquationEndpoint and hsem remain open. -/
#print axioms AspisRefine.Semantic.scalarLaneAt_windows
#print axioms AspisRefine.Semantic.semanticPackedValue_model
#print axioms AspisRefine.Semantic.semantic_packed_model_refines
#print axioms AspisRefine.Semantic.exactPackingBasis
#print axioms AspisRefine.Semantic.semanticPackedLane_scalar
#print axioms AspisRefine.Semantic.semantic_laneAt_scalar
#print axioms AspisRefine.Semantic.semantic_packed_laneAt_refines
#print axioms AspisRefine.Semantic.composition_parts_model_refines
#print axioms AspisRefine.Semantic.terminal_parts_model_refines
#print axioms AspisRefine.SemanticTranscript.verify_finish_carried_fields
#print axioms AspisRefine.SemanticTranscript.verified_carried_fields
#check @AspisRefine.Messages.DigFact_readers
#check @AspisRefine.Messages.DigFact_relationInputs
#check @AspisRefine.Join.SemEndpoint
#print axioms AspisRefine.Messages.DigFact_readers
#print axioms AspisRefine.Messages.DigFact_relationInputs
