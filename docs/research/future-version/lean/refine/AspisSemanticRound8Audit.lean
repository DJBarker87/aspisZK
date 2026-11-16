import AspisSemanticDigestInsert
import AspisSemanticModelInputs
import AspisSemanticPacked
import AspisSemanticPointSelectors
import AspisSemanticScalarFinish
import AspisSemanticSelectorBits
import AspisSemanticSelectorExpand
import AspisSemanticSelectorModel
import AspisSemanticSelectorSplit
import AspisSemanticScheduleModel
import AspisDigFactReaders
import AspisDigRelationInputs

/-! Focused round-eight audit; no endpoint closure is asserted. -/

#print axioms AspisRefine.Semantic.packed_add_cell
#print axioms AspisRefine.Semantic.digest_insert_refines
#print axioms AspisRefine.Semantic.semanticBase
#print axioms AspisRefine.Semantic.semanticDigest
#print axioms AspisRefine.Semantic.semanticPublic
#print axioms AspisRefine.Semantic.semanticOpenings
#print axioms AspisRefine.Semantic.semanticDigestGroup
#print axioms AspisRefine.Semantic.semantic_packed_factor
#print axioms AspisRefine.Semantic.semanticPackedValue
#print axioms AspisRefine.Semantic.semantic_packed_refines
#print axioms AspisRefine.Semantic.selector_expand_refines
#print axioms AspisRefine.Semantic.selectorPointHigh
#print axioms AspisRefine.Semantic.selectorPointLow
#print axioms AspisRefine.Semantic.point_selectors_refines
#print axioms AspisRefine.Semantic.lift_base_refines
#print axioms AspisRefine.Semantic.scalar_finish_refines
#print axioms AspisRefine.Semantic.selector_bitWeight_succ
#print axioms AspisRefine.Semantic.selectorBitValue
#print axioms AspisRefine.Semantic.selector_bitValue_append
#print axioms AspisRefine.Semantic.selector_bitFactor_zero
#print axioms AspisRefine.Semantic.selector_expand_append
#print axioms AspisRefine.Semantic.selector_expand_bits
#print axioms AspisRefine.Semantic.selectorSplit
#print axioms AspisRefine.Semantic.selectorExpandValue
#print axioms AspisRefine.Semantic.selector_expand_loop_refines
#print axioms AspisRefine.Semantic.point_selectors_model
#print axioms AspisRefine.Semantic.selectorSplitValue
#print axioms AspisRefine.Semantic.selector_split_refines
#print axioms AspisRefine.Semantic.high_sum_model
#print axioms AspisRefine.Semantic.point_schedule_model

#check @AspisRefine.Messages.DigFact_readers
#check @AspisRefine.Messages.DigFact_relationInputs
#check @AspisRefine.Join.SemEndpoint
#print axioms AspisRefine.Messages.DigFact_readers
#print axioms AspisRefine.Messages.DigFact_relationInputs
