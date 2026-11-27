import AspisWithdrawEncodingGoals18
import AspisPoolHashLaneEncode3

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix18 AspisRefine.Pool AspisRefine.PoolHash3 AspisRefine.PoolHash1
open aspis_statement.pool_v1.pair_forest_terminal

/-- The validated branch already supplies success of the nested encoder. -/
theorem result_afterstate4 (r : TerminalResult18)
    (h : validate_result r = .ok (.Ok ())) :
    ∃ a, aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      r.verified_afterstate = .ok (.Ok a) := by
  unfold validate_result at h
  pool_reject_true
  pool_reject_true
  obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
  cases v with
  | Err e =>
    simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      validate_result.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1PairForestTerminalFormatErrorV1.call_once] at h
  | Ok lane =>
    simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    split at h
    · simp at h
    · obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
      cases v with
      | Ok a => exact ⟨a,hv⟩
      | Err e =>
        simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          validate_result.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairVerifierTransportErrorV1PoolV1PairForestTerminalFormatErrorV1.call_once] at h

theorem result_encoding4 : ResultEncodingGoal18 := by
  intro result valid
  obtain ⟨a,afterstate⟩ := result_afterstate4 result valid
  have hs : encode_pool_v1_pair_forest_terminal_result_v1 result
      ⦃ fun out => ∃ bytes, out = .Ok bytes ⦄ := by
    unfold encode_pool_v1_pair_forest_terminal_result_v1
    rw [valid]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,afterstate,
      digest_encoder_returns,core.result.Result.map_err]
    unfold RESULT_MASTER_OFFSET RESULT_SELECTED_LANE_OFFSET RESULT_NULLIFIER_OFFSET RESULT_AFTERSTATE_OFFSET
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice]; scalar_tac)
    all_goals exact ⟨_,rfl⟩
  obtain ⟨_,he,bytes,rfl⟩ := spec_result hs
  exact ⟨bytes,he⟩

#print axioms result_afterstate4
#print axioms result_encoding4
end AspisRefine.PoolHash4
