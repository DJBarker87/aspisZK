import AspisSemanticArrayValues
import AspisSemanticBaseMultiply
import AspisSemanticHighRanges
import AspisSemanticHighSum
import AspisSemanticOccupancyAccumulate
import AspisSemanticPackedWindow
import AspisSemanticPathAccumulate
import AspisSemanticPreweighted
import AspisSemanticPreweightedCells
import AspisSemanticPreweightedLoop
import AspisSemanticPreweightedPack
import AspisSemanticPreweightedUpdate
import AspisSemanticReconstruct10
import AspisSemanticScheduleAccumulate
import AspisSemanticScheduleInitialMap
import AspisSemanticScheduleSetup
import AspisSemanticScheduleValues
import AspisSemanticSharedPreweighted
import AspisSemanticSharedPreweightedLoop
import AspisSemanticSharedPreweightedUpdate
import AspisSemanticValueAccumulate
import AspisSemanticValueBits0
import AspisSemanticValueBits1
import AspisSemanticValueBits2
import AspisSemanticValueFactor
import AspisSemanticValueRange
import AspisSemanticValueSelectors
import TrustedStd_rangeClone
import AspisDigFactReaders
import AspisJoinInterface

/-! Focused round-seven declaration audit, importing cached source-matched
objects. This is not a frozen-manifest replay or an endpoint closure. -/

#print axioms AspisRefine.Semantic.array_value_list
#print axioms AspisRefine.Semantic.mul_base_word_refines
#print axioms AspisRefine.Semantic.sum_high_one_refines
#print axioms AspisRefine.Semantic.sum_high_pair_refines
#print axioms AspisRefine.Semantic.highValue
#print axioms AspisRefine.Semantic.highSum
#print axioms AspisRefine.Semantic.sum_high_range_refines
#print axioms AspisRefine.Semantic.occupancy_expected_refines
#print axioms AspisRefine.Semantic.add_occupancy_refines
#print axioms AspisRefine.Semantic.packedWindow
#print axioms AspisRefine.Semantic.preweighted_group_window
#print axioms AspisRefine.Semantic.add_path_refines
#print axioms AspisRefine.Semantic.preweighted_group_zero
#print axioms AspisRefine.Semantic.add_preweighted_refines
#print axioms AspisRefine.Semantic.preweightedLane
#print axioms AspisRefine.Semantic.preweighted_offsets
#print axioms AspisRefine.Semantic.preweighted_cell
#print axioms AspisRefine.Semantic.preweighted_loop
#print axioms AspisRefine.Semantic.preweighted_lanes
#print axioms AspisRefine.Semantic.preweightedGroup
#print axioms AspisRefine.Semantic.preweighted_pack
#print axioms AspisRefine.Semantic.preweighted_update
#print axioms AspisRefine.Semantic.reconstruct10_refines
#print axioms AspisRefine.Semantic.add_schedule_refines
#print axioms AspisRefine.Semantic.initial_cell_refines
#print axioms AspisRefine.Semantic.initial_map_refines
#print axioms AspisRefine.Semantic.initial_absorption_refines
#print axioms AspisRefine.Semantic.scheduleInitialValues
#print axioms AspisRefine.Semantic.scheduleAbsorptionValues
#print axioms AspisRefine.Semantic.add_shared_preweighted_refines
#print axioms AspisRefine.Semantic.shared_preweighted_loop
#print axioms AspisRefine.Semantic.shared_preweighted_lanes_eq
#print axioms AspisRefine.Semantic.shared_preweighted_update
#print axioms AspisRefine.Semantic.add_value_refines
#print axioms AspisRefine.Semantic.valueBit
#print axioms AspisRefine.Semantic.value_bits0_refines
#print axioms AspisRefine.Semantic.value_bits1_refines
#print axioms AspisRefine.Semantic.value_bits2_refines
#print axioms AspisRefine.Semantic.valueAccumulationSource
#print axioms AspisRefine.Semantic.add_value_factor
#print axioms AspisRefine.Semantic.valueRangeSource
#print axioms AspisRefine.Semantic.value_range_refines
#print axioms AspisRefine.Semantic.value_row_address
#print axioms AspisRefine.Semantic.value_selector_cell
#print axioms AspisRefine.Semantic.value_selectors_refines
#print axioms AspisContracts.TrustedStd.rangeClone

#check @AspisRefine.Messages.DigFact_readers
#check @AspisRefine.Messages.transcript_guard
#check @AspisRefine.Join.SemEndpoint
#print axioms AspisRefine.Messages.DigFact_readers
#print axioms AspisRefine.Messages.transcript_guard
