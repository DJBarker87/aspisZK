import AspisStage2Transport

/-! Focused joint import and accepted-axiom audit, not a release replay. -/
#print axioms AspisRefine.Stage2.entry_emitted
#print axioms AspisRefine.Stage2.entry_success
#print axioms AspisRefine.Stage2.entry_success_mono
#print axioms AspisRefine.Stage2.capture_success
#print axioms AspisRefine.Stage2.finish_success
#print axioms AspisRefine.Stage2.rust_accepts_cut
#print axioms AspisRefine.Stage2.observed_acceptance_iff
#print axioms AspisRefine.Stage2.observed_emitted_iff
#print axioms AspisRefine.Stage2.observed_runtime_iff
#print axioms AspisRefine.Join.details_to_model
#print axioms AspisRefine.Join.model_accepts_off33
#print axioms AspisRefine.Stage2.deployed_acceptance
#print axioms AspisRefine.Stage2.entry_covered
#print axioms AspisRefine.Stage2.rust_refines
#print axioms AspisRefine.Stage2.rust_failure_bound
#check @AspisRefine.Stage2.rust_refines
#check @AspisRefine.Stage2.rust_failure_bound
