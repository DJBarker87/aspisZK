import AspisR33Acceptance

/-! Focused R33 phase 2b statement and axiom audit. Model only, deployed packed
`verify_hooked`, two-fold schedule; external-certificate and one-fold variants
excluded. Imports cached focused targets; this is not a manifest replay. -/
set_option format.width 110
set_option pp.proofs false

#check @AspisR33.FinalPartR33
#print axioms AspisR33.FinalPartR33

#check @AspisR33.verifySR33
#print axioms AspisR33.verifySR33

#check @AspisR33.verifySR33_accepted
#print axioms AspisR33.verifySR33_accepted

#check @AspisR33.arithmeticSR33
#print axioms AspisR33.arithmeticSR33

#check @AspisR33.dV_aspisR33
#print axioms AspisR33.dV_aspisR33

#check @AspisR33.accepted_detailsSR33
#print axioms AspisR33.accepted_detailsSR33

#check @AspisR33.decision_budgetSR33
#print axioms AspisR33.decision_budgetSR33

#check @AspisR33.decision_budget_r1R33
#print axioms AspisR33.decision_budget_r1R33

#check @AspisR33.FinalPartR33.toOld
#print axioms AspisR33.FinalPartR33.toOld

#check @AspisR33.AspisChecksR33
#print axioms AspisR33.AspisChecksR33

#check @AspisR33.Checks.SelChecks
#print axioms AspisR33.Checks.SelChecks

#check @AspisR33.Checks.ofTypedS
#print axioms AspisR33.Checks.ofTypedS

#check @AspisR33.Checks.f_ww
#print axioms AspisR33.Checks.f_ww

#check @AspisR33.Checks.p0_ww
#print axioms AspisR33.Checks.p0_ww

#check @AspisR33.Checks.p1_ww
#print axioms AspisR33.Checks.p1_ww

#check @AspisR33.Checks.alpha0_ww
#print axioms AspisR33.Checks.alpha0_ww

#check @AspisR33.Checks.alpha1_ww
#print axioms AspisR33.Checks.alpha1_ww

#check @AspisR33.Checks.Y_ww
#print axioms AspisR33.Checks.Y_ww

#check @AspisR33.Checks.c0_ww
#print axioms AspisR33.Checks.c0_ww

#check @AspisR33.Checks.gamma_ww
#print axioms AspisR33.Checks.gamma_ww

#check @AspisR33.Checks.kappa_ww
#print axioms AspisR33.Checks.kappa_ww

#check @AspisR33.Checks.F_ww
#print axioms AspisR33.Checks.F_ww

#check @AspisR33.Checks.F0_ww
#print axioms AspisR33.Checks.F0_ww

#check @AspisR33.Checks.observe_second
#print axioms AspisR33.Checks.observe_second

#check @AspisR33.Checks.bnd_ww
#print axioms AspisR33.Checks.bnd_ww

#check @AspisR33.Checks.fin_ww
#print axioms AspisR33.Checks.fin_ww

#check @AspisR33.Checks.values_ww
#print axioms AspisR33.Checks.values_ww

#check @AspisR33.Checks.firstBatch_congr
#print axioms AspisR33.Checks.firstBatch_congr

#check @AspisR33.Checks.firstBatch_ww
#print axioms AspisR33.Checks.firstBatch_ww

#check @AspisR33.Checks.finalPart_ww
#print axioms AspisR33.Checks.finalPart_ww

#check @AspisR33.Checks.late_rows
#print axioms AspisR33.Checks.late_rows

#check @AspisR33.Checks.transport_core
#print axioms AspisR33.Checks.transport_core

#check @AspisR33.Checks.transportS
#print axioms AspisR33.Checks.transportS

#check @AspisR33.Checks.toAspisChecks
#print axioms AspisR33.Checks.toAspisChecks

#check @AspisR33.Checks.typedRows_take
#print axioms AspisR33.Checks.typedRows_take

#check @AspisR33.Checks.accepted_checks_aspis
#print axioms AspisR33.Checks.accepted_checks_aspis

#check @AspisR33.Checks.admitS
#print axioms AspisR33.Checks.admitS

#check @AspisR33.Checks.admitted_aspis
#print axioms AspisR33.Checks.admitted_aspis

#check @AspisR33.Checks.accepted_guardS
#print axioms AspisR33.Checks.accepted_guardS

#check @AspisR33.pr
#print axioms AspisR33.pr

#check @AspisR33.enrich_derived
#print axioms AspisR33.enrich_derived

#check @AspisR33.message_enrich
#print axioms AspisR33.message_enrich

#check @AspisR33.transcript_enrich
#print axioms AspisR33.transcript_enrich

#check @AspisR33.transcript_ignore33
#print axioms AspisR33.transcript_ignore33

#check @AspisR33.transcript_index
#print axioms AspisR33.transcript_index

#check @AspisR33.Starts.verifier
#print axioms AspisR33.Starts.verifier

#check @AspisR33.program_bind_assoc
#print axioms AspisR33.program_bind_assoc

#check @AspisR33.Decision.verifier
#print axioms AspisR33.Decision.verifier

#check @AspisR33.Decision.verifier_eval
#print axioms AspisR33.Decision.verifier_eval

#check @AspisR33.Decision.rows_terminal_enrich
#print axioms AspisR33.Decision.rows_terminal_enrich

#check @AspisR33.Decision.verifier_enrich
#print axioms AspisR33.Decision.verifier_enrich

#check @AspisR33.Decision.verifier_ignore33
#print axioms AspisR33.Decision.verifier_ignore33

#check @AspisR33.Decision.original
#print axioms AspisR33.Decision.original

#check @AspisR33.Decision.compiled
#print axioms AspisR33.Decision.compiled

#check @AspisR33.Decision.annotated
#print axioms AspisR33.Decision.annotated

#check @AspisR33.Decision.recorded
#print axioms AspisR33.Decision.recorded

#check @AspisR33.Decision.eval_compiled
#print axioms AspisR33.Decision.eval_compiled

#check @AspisR33.Decision.compiled_experiment_eval
#print axioms AspisR33.Decision.compiled_experiment_eval

#check @AspisR33.Compiler.compiled
#print axioms AspisR33.Compiler.compiled

#check @AspisR33.Compiler.eval_compiled
#print axioms AspisR33.Compiler.eval_compiled

#check @AspisR33.HitMass.verifier
#print axioms AspisR33.HitMass.verifier

#check @AspisR33.HitMass.original
#print axioms AspisR33.HitMass.original

#check @AspisR33.HitMass.compiled
#print axioms AspisR33.HitMass.compiled

#check @AspisR33.HitMass.recorded
#print axioms AspisR33.HitMass.recorded

#check @AspisR33.HitMass.annotated
#print axioms AspisR33.HitMass.annotated

#check @AspisR33.HitMass.projected
#print axioms AspisR33.HitMass.projected

#check @AspisR33.HitMass.original_eval
#print axioms AspisR33.HitMass.original_eval

#check @AspisR33.HitMass.compiled_eval
#print axioms AspisR33.HitMass.compiled_eval

#check @AspisR33.HitMass.projected_trace
#print axioms AspisR33.HitMass.projected_trace

#check @AspisR33.HitMass.verifier_enrich
#print axioms AspisR33.HitMass.verifier_enrich

#check @AspisR33.HitMass.recorded_eval
#print axioms AspisR33.HitMass.recorded_eval

#check @AspisR33.HitMass.first_reads
#print axioms AspisR33.HitMass.first_reads

#check @AspisR33.exp
#print axioms AspisR33.exp

#check @AspisR33.verifier_issued
#print axioms AspisR33.verifier_issued

#check @AspisR33.original_length
#print axioms AspisR33.original_length

#check @AspisR33.projected_first_reads
#print axioms AspisR33.projected_first_reads

#check @AspisR33.fallback_rejectsR33
#print axioms AspisR33.fallback_rejectsR33

#check @AspisR33.accepted_derived33
#print axioms AspisR33.accepted_derived33

#check @AspisR33.Run.input
#print axioms AspisR33.Run.input

#check @AspisR33.Run.reached40
#print axioms AspisR33.Run.reached40

#check @AspisR33.Run.terminal40
#print axioms AspisR33.Run.terminal40

#check @AspisR33.Run.run40
#print axioms AspisR33.Run.run40

#check @AspisR33.Run.reached_take33
#print axioms AspisR33.Run.reached_take33

#check @AspisR33.Run.accepted40
#print axioms AspisR33.Run.accepted40

#check @AspisR33.Run.decision_read40
#print axioms AspisR33.Run.decision_read40

#check @AspisR33.Run.slots_read40
#print axioms AspisR33.Run.slots_read40

#check @AspisR33.Run.consistent40
#print axioms AspisR33.Run.consistent40

#check @AspisR33.Run.distinct_bound40
#print axioms AspisR33.Run.distinct_bound40

#check @AspisR33.Run.chain_reads40
#print axioms AspisR33.Run.chain_reads40

#check @AspisR33.Run.transcript_eq_of_chains
#print axioms AspisR33.Run.transcript_eq_of_chains

#check @AspisR33.Run.view_run40
#print axioms AspisR33.Run.view_run40

#check @AspisR33.Run.frame_eq40
#print axioms AspisR33.Run.frame_eq40

#check @AspisR33.Run.firstCell_mem40
#print axioms AspisR33.Run.firstCell_mem40

#check @AspisR33.Run.frame_read40
#print axioms AspisR33.Run.frame_read40

#check @AspisR33.Run.frames40
#print axioms AspisR33.Run.frames40

#check @AspisR33.Run.targets40
#print axioms AspisR33.Run.targets40

#check @AspisR33.Run.maps_eq_builder40
#print axioms AspisR33.Run.maps_eq_builder40

#check @AspisR33.Run.accepted_checks40
#print axioms AspisR33.Run.accepted_checks40

#check @AspisR33.Checked.output40
#print axioms AspisR33.Checked.output40

#check @AspisR33.Checked.rows40
#print axioms AspisR33.Checked.rows40

#check @AspisR33.Checked.verifier_enrich40
#print axioms AspisR33.Checked.verifier_enrich40

#check @AspisR33.Checked.recorded_eval40
#print axioms AspisR33.Checked.recorded_eval40

#check @AspisR33.Checked.original_view40
#print axioms AspisR33.Checked.original_view40

#check @AspisR33.Checked.recorded_view40
#print axioms AspisR33.Checked.recorded_view40

#check @AspisR33.Checked.original_fixed40
#print axioms AspisR33.Checked.original_fixed40

#check @AspisR33.Checked.annotated_fixed40
#print axioms AspisR33.Checked.annotated_fixed40

#check @AspisR33.Checked.message_idem
#print axioms AspisR33.Checked.message_idem

#check @AspisR33.Checked.canonical_valid40
#print axioms AspisR33.Checked.canonical_valid40

#check @AspisR33.Checked.restore_canon_late
#print axioms AspisR33.Checked.restore_canon_late

#check @AspisR33.Checked.rows_gen
#print axioms AspisR33.Checked.rows_gen

#check @AspisR33.Checked.ok_gen
#print axioms AspisR33.Checked.ok_gen

#check @AspisR33.Checked.rows_eq40
#print axioms AspisR33.Checked.rows_eq40

#check @AspisR33.Checked.output_statement40
#print axioms AspisR33.Checked.output_statement40

#check @AspisR33.Checked.accepted_checks_canon40
#print axioms AspisR33.Checked.accepted_checks_canon40

#check @AspisR33.Checked.CheckedAcceptanceC4_40
#print axioms AspisR33.Checked.CheckedAcceptanceC4_40

#check @AspisR33.Checked.original_clean40
#print axioms AspisR33.Checked.original_clean40

#check @AspisR33.Checked.checked_acceptance40
#print axioms AspisR33.Checked.checked_acceptance40

#check @AspisR33.Checked.compiledRows40
#print axioms AspisR33.Checked.compiledRows40

#check @AspisR33.Checked.CheckedAcceptance40
#print axioms AspisR33.Checked.CheckedAcceptance40

#check @AspisR33.Checked.fibre_checks40
#print axioms AspisR33.Checked.fibre_checks40

#check @AspisR33.SameInput33
#print axioms AspisR33.SameInput33

#check @AspisR33.SameView33
#print axioms AspisR33.SameView33

#check @AspisR33.r1_chain_ignore33
#print axioms AspisR33.r1_chain_ignore33

#check @AspisR33.builder_congr
#print axioms AspisR33.builder_congr

#check @AspisR33.extractor_words_congr
#print axioms AspisR33.extractor_words_congr

#check @AspisR33.extractor_input_congr
#print axioms AspisR33.extractor_input_congr

#check @AspisR33.verifier_input_congr
#print axioms AspisR33.verifier_input_congr

#check @AspisR33.original_ignore33
#print axioms AspisR33.original_ignore33

#check @AspisR33.recorded_ignore33
#print axioms AspisR33.recorded_ignore33

#check @AspisR33.exp_ignore33
#print axioms AspisR33.exp_ignore33

#check @AspisR33.exp_extractor_input_ignore33
#print axioms AspisR33.exp_extractor_input_ignore33

#check @AspisR33.replaceSlot33
#print axioms AspisR33.replaceSlot33

#check @AspisR33.exp_replaceSlot33
#print axioms AspisR33.exp_replaceSlot33

#check @AspisR33.exp_replaceSlot33_extractor
#print axioms AspisR33.exp_replaceSlot33_extractor

#check @AspisR33.accepted_run_pair33
#print axioms AspisR33.accepted_run_pair33
