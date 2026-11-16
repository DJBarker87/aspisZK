import AspisPoolWholeProcessStep

set_option pp.deepTerms true

namespace AspisRefine.Pool

#check @keys_repeat_false
#print axioms keys_repeat_false

#check @account_index_bound
#print axioms account_index_bound

#check @unique_accounts_disjoint
#print axioms unique_accounts_disjoint

#check @spend_layout_checks
#print axioms spend_layout_checks

#check @range_account_index
#print axioms range_account_index

#check @prepare_layout_call
#print axioms prepare_layout_call

#check @terminal_write_locations
#print axioms terminal_write_locations

#check @layout_prefix_token_disjoint
#print axioms layout_prefix_token_disjoint

#check @terminal_page_index_source
#print axioms terminal_page_index_source

#check @marker_stage_thread
#print axioms marker_stage_thread

#check @write_trace_apply
#print axioms write_trace_apply

#check @prepare_terminal_creation_exact
#print axioms prepare_terminal_creation_exact

#check @settle_withdrawal_calls_exact
#print axioms settle_withdrawal_calls_exact

#check @copied_delta_physical
#print axioms copied_delta_physical

#check @terminal_handler_final_step
#print axioms terminal_handler_final_step

#check @terminal_process_final_step
#print axioms terminal_process_final_step

end AspisRefine.Pool
