import AspisPoolPaymentBridge
import AspisPoolPlannedPayment
import AspisPoolSettlementPath
import AspisPoolSuccess
import AspisPoolTerminalPlan
import AspisPoolVerifierPredicate
import AspisPoolWithdrawalAccounts
import AspisPoolWithdrawalAuthority
import AspisPoolWithdrawalDelta
import AspisPoolWithdrawalIdentity
import AspisPoolWithdrawalInfos
import AspisPoolWithdrawalModel
import AspisPoolWithdrawalPlan
import AspisPoolWithdrawalSettle
import contracts.S2TrustedSdkBorrow_poolAccountInfoClone


#check @AspisRefine.Pool.withdrawal_authority_key
#print axioms AspisRefine.Pool.withdrawal_authority_key
#check @AspisRefine.Pool.transfer_plan_none
#print axioms AspisRefine.Pool.transfer_plan_none
#check @AspisRefine.Pool.terminal_plan_calls
#print axioms AspisRefine.Pool.terminal_plan_calls
#check @AspisRefine.Pool.key_ne_of_eq_false
#print axioms AspisRefine.Pool.key_ne_of_eq_false
#check @AspisRefine.Pool.withdrawal_five_values
#print axioms AspisRefine.Pool.withdrawal_five_values
#check @AspisRefine.Pool.terminal_handler_calls
#print axioms AspisRefine.Pool.terminal_handler_calls
#check @AspisRefine.Pool.prepare_terminal_plan
#print axioms AspisRefine.Pool.prepare_terminal_plan
#check @AspisRefine.Pool.terminal_write_boundaries
#print axioms AspisRefine.Pool.terminal_write_boundaries
#check @AspisRefine.Pool.terminal_process_call
#print axioms AspisRefine.Pool.terminal_process_call
#check @AspisRefine.Pool.delta_keys_distinct
#print axioms AspisRefine.Pool.delta_keys_distinct
#check @AspisRefine.Pool.delta_refines_model
#print axioms AspisRefine.Pool.delta_refines_model
#check @AspisRefine.Pool.checked_plan_values
#print axioms AspisRefine.Pool.checked_plan_values
#check @AspisRefine.Pool.key_eq_of_ne_false
#print axioms AspisRefine.Pool.key_eq_of_ne_false
#check @AspisRefine.Pool.exact_delta_values
#print axioms AspisRefine.Pool.exact_delta_values
#check @AspisRefine.Pool.withdrawal_plan_present
#print axioms AspisRefine.Pool.withdrawal_plan_present
#check @AspisRefine.Pool.planned_payment_fields
#print axioms AspisRefine.Pool.planned_payment_fields
#check @AspisRefine.Pool.settle_withdrawal_calls
#print axioms AspisRefine.Pool.settle_withdrawal_calls
#check @AspisRefine.Pool.solana_signed_copy_two
#print axioms AspisRefine.Pool.solana_signed_copy_two
#check @AspisRefine.Pool.settle_solana_boundary
#print axioms AspisRefine.Pool.settle_solana_boundary
#check @AspisRefine.Pool.identity_plan_calls
#print axioms AspisRefine.Pool.identity_plan_calls
#check @AspisRefine.Pool.withdrawal_infos_order
#print axioms AspisRefine.Pool.withdrawal_infos_order
#check @AspisRefine.Pool.planned_settlement_payment
#print axioms AspisRefine.Pool.planned_settlement_payment
#check @AspisRefine.Pool.terminal_settlement_bridge
#print axioms AspisRefine.Pool.terminal_settlement_bridge
#check @AspisRefine.Pool.verifierInvocation_accepts
#print axioms AspisRefine.Pool.verifierInvocation_accepts
#check @AspisRefine.Pool.terminal_verifier_accepts
#print axioms AspisRefine.Pool.terminal_verifier_accepts
#check AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone
#print axioms AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone
#check AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo
#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo
