import AspisR33FirstReadPrefix

/-! R33 phase 2c compiled-prefix declaration/axiom audit. Model only, deployed
packed `verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variants excluded. No manifest replay or final_decodes claim. -/
set_option autoImplicit false
set_option pp.universes false
set_option pp.fullNames true
set_option format.width 120

#check @AspisR33.effectiveMessage
#print axioms AspisR33.effectiveMessage

#check @AspisR33.effectiveProof
#print axioms AspisR33.effectiveProof

#check @AspisR33.effectiveProof_off33
#print axioms AspisR33.effectiveProof_off33

#check @AspisR33.effectiveMessage_eq
#print axioms AspisR33.effectiveMessage_eq

#check @AspisR33.transcript_effective
#print axioms AspisR33.transcript_effective

#check @AspisR33.chain_effective
#print axioms AspisR33.chain_effective

#check @AspisR33.rows_effective
#print axioms AspisR33.rows_effective

#check @AspisR33.starts_effective
#print axioms AspisR33.starts_effective

#check @AspisR33.FinalShape.LatePayload
#print axioms AspisR33.FinalShape.LatePayload

#check @AspisR33.FinalShape.derived_payload
#print axioms AspisR33.FinalShape.derived_payload

#check @AspisR33.FinalShape.entry_message
#print axioms AspisR33.FinalShape.entry_message

#check @AspisR33.FinalShape.entry_message_off33
#print axioms AspisR33.FinalShape.entry_message_off33

#check @AspisR33.FinalShape.latePayload_enrich
#print axioms AspisR33.FinalShape.latePayload_enrich

#check @AspisR33.FinalShape.latePayload_of_checks
#print axioms AspisR33.FinalShape.latePayload_of_checks

#check @AspisR33.FinalShape.effective_latePayload
#print axioms AspisR33.FinalShape.effective_latePayload

#check @AspisR33.FinalLiteral.LateLiteral
#print axioms AspisR33.FinalLiteral.LateLiteral

#check @AspisR33.FinalLiteral.lateLiteral_of_canon
#print axioms AspisR33.FinalLiteral.lateLiteral_of_canon

#check @AspisR33.FinalLiteral.lateLiteral_enrich
#print axioms AspisR33.FinalLiteral.lateLiteral_enrich

#check @AspisR33.FinalLiteral.effective_lateLiteral
#print axioms AspisR33.FinalLiteral.effective_lateLiteral

#check @AspisR33.FinalLegacy.Valid40
#print axioms AspisR33.FinalLegacy.Valid40

#check @AspisR33.FinalLegacy.effective_valid40
#print axioms AspisR33.FinalLegacy.effective_valid40

#check @AspisR33.FinalLegacy.message_eq40
#print axioms AspisR33.FinalLegacy.message_eq40

#check @AspisR33.FinalLegacy.erased_transcript_eq40
#print axioms AspisR33.FinalLegacy.erased_transcript_eq40

#check @AspisR33.FinalLegacy.chain_eval_eq40
#print axioms AspisR33.FinalLegacy.chain_eval_eq40

#check @AspisR33.FinalLegacy.chain_firstCell_eq40
#print axioms AspisR33.FinalLegacy.chain_firstCell_eq40

#check @AspisR33.FinalLegacy.restricted_trace_eq40
#print axioms AspisR33.FinalLegacy.restricted_trace_eq40

#check @AspisR33.FinalLegacy.actual_prefix40
#print axioms AspisR33.FinalLegacy.actual_prefix40

#check @AspisR33.FinalBridgeStatement.rawTrace40
#print axioms AspisR33.FinalBridgeStatement.rawTrace40

#check @AspisR33.FinalBridgeStatement.DecodesAndFollows40
#print axioms AspisR33.FinalBridgeStatement.DecodesAndFollows40

#check @AspisR33.FinalRun.L
#print axioms AspisR33.FinalRun.L

#check @AspisR33.FinalRun.p
#print axioms AspisR33.FinalRun.p

#check @AspisR33.FinalRun.hD
#print axioms AspisR33.FinalRun.hD

#check @AspisR33.FinalRun.addressProof
#print axioms AspisR33.FinalRun.addressProof

#check @AspisR33.FinalRun.trace
#print axioms AspisR33.FinalRun.trace

#check @AspisR33.FinalRun.restricted_trace_eq40
#print axioms AspisR33.FinalRun.restricted_trace_eq40

#check @AspisR33.FinalRun.proverPrefix
#print axioms AspisR33.FinalRun.proverPrefix

#check @AspisR33.FinalRun.original_split
#print axioms AspisR33.FinalRun.original_split

#check @AspisR33.FinalRun.exp_prefix
#print axioms AspisR33.FinalRun.exp_prefix

#check @AspisR33.FinalBefore.run_cells
#print axioms AspisR33.FinalBefore.run_cells

#check @AspisR33.FinalAddr.decodes_and_follows
#print axioms AspisR33.FinalAddr.decodes_and_follows

#check @AspisR33.FinalBridge.rawTrace_effective
#print axioms AspisR33.FinalBridge.rawTrace_effective

#check @AspisR33.FinalBridge.decodes_and_follows40
#print axioms AspisR33.FinalBridge.decodes_and_follows40

#check @AspisR33.FirstReadPrefix.prover_decodes_and_follows40
#print axioms AspisR33.FirstReadPrefix.prover_decodes_and_follows40
