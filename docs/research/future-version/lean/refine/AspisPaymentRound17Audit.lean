import AspisPaymentRuntimeTargets

set_option pp.fullNames true
set_option pp.deepTerms true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000

-- Focused final statement/axiom audit; no package-wide replay.
#check @AspisRefine.Payment.Codecs.withdrawal_fields
#print axioms AspisRefine.Payment.Codecs.withdrawal_fields
#check @AspisRefine.Payment.Codecs.result_fields
#print axioms AspisRefine.Payment.Codecs.result_fields
#check @AspisRefine.Payment.Codecs.verifier_request_size
#print axioms AspisRefine.Payment.Codecs.verifier_request_size
#check @AspisRefine.Payment.Codecs.request_off_length
#print axioms AspisRefine.Payment.Codecs.request_off_length
#check @AspisRefine.Payment.payment_cpi_call
#print axioms AspisRefine.Payment.payment_cpi_call
#check @AspisRefine.Payment.payment_meta_entry
#print axioms AspisRefine.Payment.payment_meta_entry
#check @AspisRefine.Payment.observe_last
#print axioms AspisRefine.Payment.observe_last
#check @AspisRefine.Payment.observe_empty
#print axioms AspisRefine.Payment.observe_empty
#check @AspisRefine.Payment.observe_last_empty
#print axioms AspisRefine.Payment.observe_last_empty
#check @AspisRefine.Payment.payment_return_shape
#print axioms AspisRefine.Payment.payment_return_shape
#check @AspisRefine.Payment.source_trace_of_bytes
#print axioms AspisRefine.Payment.source_trace_of_bytes
#check @AspisRefine.Payment.payment_form5_write
#print axioms AspisRefine.Payment.payment_form5_write
#check @AspisRefine.Payment.payment_return_from_trace
#print axioms AspisRefine.Payment.payment_return_from_trace
#check @AspisRefine.Payment.payment_runtime_graph
#print axioms AspisRefine.Payment.payment_runtime_graph
#check @AspisRefine.Payment.payment_runtime_from_forms
#print axioms AspisRefine.Payment.payment_runtime_from_forms
#check @AspisRefine.Payment.supported_loader_cases
#print axioms AspisRefine.Payment.supported_loader_cases
#check @AspisRefine.Payment.verifier_program_checks
#print axioms AspisRefine.Payment.verifier_program_checks
#check @AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites
#print axioms AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites
#check @AspisContracts.RuntimeReturnData.paymentSetWrite
#print axioms AspisContracts.RuntimeReturnData.paymentSetWrite
