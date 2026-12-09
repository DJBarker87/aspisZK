import AspisAdapterScan

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.historical_anchor

/-- The exact result fields selected by emit_result, without a codec premise. -/
def statementResult : PoolV1PairForestTerminalStatementV1 → PoolV1PairForestTerminalResultV1
  | .PrivateTransfer c p => {
      transition_kind := .PrivateTransfer, master_account := c.master_account,
      selected_lane_account := c.selected_lane_account, output_lane := c.output_lane,
      nullifier := p.nullifier, verified_afterstate := c.lane_transition.candidate_afterstate }
  | .Withdrawal c p => {
      transition_kind := .Withdrawal, master_account := c.master_account,
      selected_lane_account := c.selected_lane_account, output_lane := c.output_lane,
      nullifier := p.nullifier, verified_afterstate := c.lane_transition.candidate_afterstate }

/-- The owned adapter's returned buffer is the encoding of its checked statement
result. The runtime wrapper's set_return_data call is a separate boundary. -/
theorem emit_result_success (statement : PoolV1PairForestTerminalStatementV1)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.emit_result statement = .ok (.Ok bytes)) :
    validate_pool_v1_pair_forest_terminal_result_against_statement_v1 statement
      (statementResult statement) = .ok (.Ok ()) ∧
    encode_pool_v1_pair_forest_terminal_result_v1 (statementResult statement) = .ok (.Ok bytes) ∧
    bytes.val.length = 792 := by
  cases statement <;> (
    unfold r1_pool_adapter.emit_result at h
    simp only [PoolV1PairForestTerminalStatementV1.transition_kind,
      PoolV1PairForestTerminalStatementV1.common,PoolV1PairForestTerminalStatementV1.nullifier,bind_ok] at h
    obtain ⟨valid,hv,h⟩ := bind_ok_inv _ _ _ h
    cases valid with
    | Err e =>
      simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        r1_pool_adapter.emit_result.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once] at h
    | Ok u =>
      cases u
      simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨encoded,he,h⟩ := bind_ok_inv _ _ _ h
      cases encoded with
      | Err e =>
        simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          r1_pool_adapter.emit_result.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once] at h
      | Ok encoded =>
        simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift] at h
        obtain ⟨size,_,h⟩ := bind_ok_inv _ _ _ h
        split at h
        · have he := Result.ok_injective h; cases he
        · obtain ⟨magic,_,h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨s1,_,h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨ne,_,h⟩ := bind_ok_inv _ _ _ h
          split at h
          · have he := Result.ok_injective h; cases he
          · have heout := Result.ok_injective h
            cases heout
            exact ⟨hv,he,bytes.property⟩)

#print axioms emit_result_success
end AspisRefine.Adapter
