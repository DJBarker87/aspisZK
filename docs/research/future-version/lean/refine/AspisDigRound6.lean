import AspisDigRound5
import AspisDigSchedule
import AspisDigOperations
import AspisDigScheduleRun
import AspisDigPublicInit

/-! Round-6 coherent overlay; value interface only. See P0-DIG.md for the
separation between the byte-operation schedule and emitted caller control flow. -/
#print axioms AspisRefine.FinalRows.final_value
#print axioms AspisRefine.FinalRows.resumed_final_model
#print axioms AspisRefine.FinalRows.state_roundtrip
#print axioms AspisRefine.FinalRows.observed_model
#print axioms AspisRefine.FinalRows.row33_model
#print axioms AspisRefine.FinalRows.state32_saved
#print axioms AspisRefine.FinalRows.row33_rowsR33
#print axioms AspisRefine.FinalRows.scheduledRows_model
#print axioms AspisRefine.Operations.row_eq
#print axioms AspisRefine.Operations.run_eq
#print axioms AspisRefine.Operations.run40_value
#print axioms AspisRefine.Operations.chain_value
#print axioms AspisRefine.Operations.run40_outputs

#print axioms AspisRefine.ScheduleRun.parts_flat
#print axioms AspisRefine.ScheduleRun.reify_rename_value
#print axioms AspisRefine.ScheduleRun.bounded_eq
#print axioms AspisRefine.ScheduleRun.schedule_dig_value

#print axioms AspisRefine.SemanticTranscript.public_init_behavior
