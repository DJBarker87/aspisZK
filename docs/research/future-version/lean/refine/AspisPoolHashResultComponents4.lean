import AspisPoolHashAfterstateReverse4
import AspisPoolHashResultEncoding4

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment.Codecs
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.pair_terminal

theorem pool_result_encoded_valid4 (r : PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize)
    (h : encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b)) :
    validate_result r = .ok (.Ok ()) := by
  unfold encode_pool_v1_pair_forest_terminal_result_v1 at h
  obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
  cases v with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp at h
  | Ok u => cases u; exact hv


theorem pool_afterstate_encoded_valid4 (a : PoolV1PairVerifiedAfterstateV1)
    (b : Array U8 688#usize)
    (h : encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok b)) :
    validate_verified_afterstate a = .ok (.Ok ()) := by
  unfold encode_pool_v1_pair_verified_afterstate_v1 at h
  obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
  cases v with
  | Ok u => cases u; exact hv
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h


theorem pool_result_bindings4 (r : PoolV1PairForestTerminalResultV1)
    (h : validate_result r = .ok (.Ok ())) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.master_account
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.selected_lane_account
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1
      r.nullifier = .ok (.Ok r.output_lane) := by
  unfold validate_result at h
  obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    obtain ⟨b,hb1,h⟩ := bind_ok_inv _ _ _ h
    cases b with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true,ite_false] at h
      obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
      cases v with
      | Err e =>
        simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          validate_result.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1PairForestTerminalFormatErrorV1.call_once] at h
      | Ok lane =>
        simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
          Aeneas.Std.bind_ok] at h
        by_cases he : r.output_lane != lane
        · simp only [he,ite_true] at h
          simp at h
        · have heq : r.output_lane = lane := by
            apply UScalar.val_eq_imp
            simpa using he
          exact ⟨hb,hb1,heq ▸ hv⟩


#print axioms pool_result_encoded_valid4
#print axioms pool_afterstate_encoded_valid4
#print axioms pool_result_bindings4
end AspisRefine.PoolHash4
