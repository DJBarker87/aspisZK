import AspisR33FinalDecoding

/-! R33 phase 2c declaration/axiom audit, including W3 and complete-exp final decoding. Model only, deployed
packed `verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variants excluded. No manifest replay or security-bound claim. -/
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

-- Phase 2c continuation: AspisR33WordRun

#check @AspisR33.WordRun.Prover
#print axioms AspisR33.WordRun.Prover

#check @AspisR33.WordRun.project
#print axioms AspisR33.WordRun.project

#check @AspisR33.WordRun.Run33
#print axioms AspisR33.WordRun.Run33

#check @AspisR33.WordRun.Run40
#print axioms AspisR33.WordRun.Run40

#check @AspisR33.WordRun.trace_eq
#print axioms AspisR33.WordRun.trace_eq

#check @AspisR33.WordRun.consistent40
#print axioms AspisR33.WordRun.consistent40

#check @AspisR33.WordRun.early_proof
#print axioms AspisR33.WordRun.early_proof

#check @AspisR33.WordRun.early_pub
#print axioms AspisR33.WordRun.early_pub

#check @AspisR33.WordRun.early_frame
#print axioms AspisR33.WordRun.early_frame

#check @AspisR33.WordRun.split
#print axioms AspisR33.WordRun.split

#check @AspisR33.WordRun.verifier_read40
#print axioms AspisR33.WordRun.verifier_read40

#check @AspisR33.WordRun.frame_read40
#print axioms AspisR33.WordRun.frame_read40

#check @AspisR33.WordRun.frameFromView_eq40
#print axioms AspisR33.WordRun.frameFromView_eq40

-- Phase 2c continuation: AspisR33FinalWords

#check @AspisR33.FinalWords.advance_read40
#print axioms AspisR33.FinalWords.advance_read40

#check @AspisR33.FinalWords.adjacent40
#print axioms AspisR33.FinalWords.adjacent40

#check @AspisR33.FinalWords.frames_before
#print axioms AspisR33.FinalWords.frames_before

#check @AspisR33.FinalWords.constructed_components40
#print axioms AspisR33.FinalWords.constructed_components40

-- Phase 2c continuation: AspisR33WordStability

#check @AspisR33.WordStability.extended
#print axioms AspisR33.WordStability.extended

#check @AspisR33.WordStability.frame_extended
#print axioms AspisR33.WordStability.frame_extended

#check @AspisR33.WordStability.words_extended
#print axioms AspisR33.WordStability.words_extended

#check @AspisR33.WordStability.original_words
#print axioms AspisR33.WordStability.original_words

#check @AspisR33.WordStability.prover_decodes_and_follows40
#print axioms AspisR33.WordStability.prover_decodes_and_follows40

-- Phase 2c continuation: AspisR33FinalDecoding

#check @AspisR33.FinalDecoding.message_enriched
#print axioms AspisR33.FinalDecoding.message_enriched

#check @AspisR33.FinalDecoding.chain_enriched
#print axioms AspisR33.FinalDecoding.chain_enriched

#check @AspisR33.FinalDecoding.exp_output
#print axioms AspisR33.FinalDecoding.exp_output

#check @AspisR33.FinalDecoding.FinalDecodes
#print axioms AspisR33.FinalDecoding.FinalDecodes

#check @AspisR33.FinalDecoding.final_decodes
#print axioms AspisR33.FinalDecoding.final_decodes
