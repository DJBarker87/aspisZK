import AspisCampaignNativeSamplerReplay
import AspisCampaignInitialRowCoverage
import AspisCampaignOpeningActualReplay
import AspisCampaignBoundaryReplay
import AspisStage2TransportOCALib
import AspisCampaignObservedBound
import AspisX2.Funs

/-! Round 13 joint X20 statement audit. Local indexed-row replay only.
No joined pinned observed-campaign theorem is claimed. -/
namespace AspisCampaign.SemanticCode
open Aeneas.Std AspisRefine
/-- Both semantic wrapping additions on the bounded rows are ordinary sums. -/
theorem indexed_rows_no_wrap (n : Nat) (hn : n ≤ 30) :
    (U8.wrapping_add 160#u8 (SemanticTranscript.byteRow n)).val = 160+n ∧
    (U8.wrapping_add (SemanticTranscript.byteRow n) 1#u8).val = n+1 := by
  have hv := SemanticTranscript.byteRow_val n (by omega)
  constructor
  · simpa only [hv] using Transcript.absorb_no_wrap (SemanticTranscript.byteRow n) (by omega)
  · rw [U8.wrapping_add_val_eq,hv]
    simp only [UScalar.size_def,show (1#u8).val = 1 from rfl]
    change (n+1)%256 = n+1
    exact Nat.mod_eq_of_lt (by omega)
end AspisCampaign.SemanticCode
set_option pp.fullNames true
set_option pp.universes true
#check @AspisCampaign.SemanticCode.model_semantic_row_log
#print axioms AspisCampaign.SemanticCode.model_semantic_row_log
#check @AspisCampaign.SemanticCode.native_block_log
#print axioms AspisCampaign.SemanticCode.native_block_log
#check @AspisCampaign.SemanticCode.native_semantic_row_covered
#print axioms AspisCampaign.SemanticCode.native_semantic_row_covered
#check @AspisCampaign.SemanticCode.native_record_state_replay
#print axioms AspisCampaign.SemanticCode.native_record_state_replay
#check @AspisCampaign.SemanticCode.native_semantic_row_replay
#print axioms AspisCampaign.SemanticCode.native_semantic_row_replay
#check @AspisCampaign.SemanticCode.native_samplers_model_replay
#print axioms AspisCampaign.SemanticCode.native_samplers_model_replay
#check @AspisCampaign.SemanticCode.model_initial_row_log
#print axioms AspisCampaign.SemanticCode.model_initial_row_log
#check @AspisCampaign.SemanticCode.native_initial_row_covered
#print axioms AspisCampaign.SemanticCode.native_initial_row_covered
#check @AspisCampaign.SemanticCode.model_opening_row_log
#print axioms AspisCampaign.SemanticCode.model_opening_row_log
#check @AspisCampaign.SemanticCode.opening_block_log
#print axioms AspisCampaign.SemanticCode.opening_block_log
#check @AspisCampaign.SemanticCode.opening_block_covered
#print axioms AspisCampaign.SemanticCode.opening_block_covered
#check @AspisCampaign.SemanticCode.opening_block_model_replay
#print axioms AspisCampaign.SemanticCode.opening_block_model_replay
#check @AspisCampaign.SemanticCode.opening_scalar_model_replay
#print axioms AspisCampaign.SemanticCode.opening_scalar_model_replay
#check @AspisCampaign.SemanticCode.actual_opening_payload_frame
#print axioms AspisCampaign.SemanticCode.actual_opening_payload_frame
#check @AspisCampaign.SemanticCode.actual_opening_scalars_model_replay
#print axioms AspisCampaign.SemanticCode.actual_opening_scalars_model_replay
#print AspisContracts.CoreArraySliceOps.sliceArrayNe
#print AspisContracts.CoreArraySliceOps.arrayMap
#print AspisContracts.CoreIteratorAny.chunksExactU8
#print AspisContracts.CoreOptionResultCombinators.unwrapOrElse
#print AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact
#print AspisContracts.TrustedStd.rangeClone
#print AspisCampaign.SourceObservations.VerifierResultFactorisation
#print AspisCampaign.SourceObservations.EntryResultFactorisation
-- Unchanged MODEL theorem; the pinned source join remains open.
#check @AspisCampaign.Observed.campaign
#print axioms AspisCampaign.Observed.campaign
#check @AspisCampaign.SemanticCode.indexed_rows_no_wrap
#print axioms AspisCampaign.SemanticCode.indexed_rows_no_wrap
