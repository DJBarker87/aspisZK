import AspisPoolSourceSteps

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_terminal

def terminalStatement (common : PoolV1PairForestTerminalCommonV1)
    (payment : PoolV1PairForestTerminalPaymentV1) :=
  match payment with
  | .PrivateTransfer p => pair_forest.transfer_terminal_statement_box_v1 common p
  | .Withdrawal p => pair_forest.withdrawal_terminal_statement_box_v1 common p

/-- A successful authenticated-result check constructs the statement from this
request's own payment and validates this result against that exact statement. -/
theorem authenticated_result_calls
    (master_account checkpoint_account lane_account : solana_pubkey.Pubkey)
    (master : PoolV1PairForestMasterV1) (checkpoint : PoolV1PairForestCheckpointV1)
    (lane : PoolV1PairForestLaneStateV1) (output_lane : U8)
    (request : PoolV1PairForestTerminalRequestV1) (result : PoolV1PairForestTerminalResultV1)
    (h : pair_forest.validate_authenticated_terminal_result_v1 master_account checkpoint_account
      lane_account master checkpoint lane output_lane request result = .ok (.Ok ())) :
    ∃ common statement,
      pair_forest.terminal_common_box_v1 master_account checkpoint_account lane_account
        master checkpoint lane output_lane result = .ok common ∧
      terminalStatement common request.public = .ok statement ∧
      validate_pool_v1_pair_forest_terminal_result_against_statement_v1 statement result = .ok (.Ok ()) := by
  unfold pair_forest.validate_authenticated_terminal_result_v1 at h
  obtain ⟨common,hcommon,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨statement,hstatement,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r,hr,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Ok unit =>
    cases unit
    exact ⟨common,statement,hcommon,hstatement,hr⟩
  | Err e =>
    simp only [core.result.Result.map_err] at h
    obtain ⟨mapped,hmapped,h⟩ := bind_ok_inv _ _ _ h
    simp at h

#print axioms authenticated_result_calls
end AspisRefine.Pool
