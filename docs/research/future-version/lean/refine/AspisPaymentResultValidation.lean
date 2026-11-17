import AspisPaymentAfterstateInverse
import AspisPaymentResultWire
import AspisPaymentDigestAgreement

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisRefine.Pool

open Lean Elab Tactic Meta in
elab "codec_pair" : tactic => withoutRecover <| withMainContext do
  for d in (← getLCtx).getFVarIds.reverse do
    if (← whnf (← inferType (mkFVar d))).isAppOf ``Prod then
      let goals ← (← getMainGoal).cases d
      replaceMainGoal (goals.toList.map (·.mvarId))
      return
  throwError "no symbolic pair"

open Lean Elab Tactic Meta in
elab "codec_reduce" : tactic => withoutRecover <| withMainContext do
  let before ← getMainTarget
  evalTactic (← `(tactic| dsimp only))
  if (← getGoals).isEmpty then return
  if before == (← getMainTarget) then throwError "no local reduction"

/-- Account and tree checks use the same verifier digest loop. -/
theorem account_tree_digest_agreement (a : Array U32 8#usize) :
    AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical a =
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical a := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
    AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop
  apply congrArg (fun step => loop step 0#usize)
  funext i
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop.body
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical_loop.body
  rfl

theorem account_digest_agreement (a : Array U32 8#usize) :
    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical a =
    AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical a := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical
    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical
    AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop
    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop
  apply congrArg (fun step => loop step 0#usize)
  funext i
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop.body
    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop.body
    AspisX1.aspis_core.field.P AspisX2.aspis_core.field.P
  rfl

theorem first_byte_agreement (a : Array U32 8#usize) :
    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.first_canonical_byte a =
    AspisX1.aspis_statement.pool_v1.pair_forest_accounts.first_canonical_byte a := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_accounts.first_canonical_byte
    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.first_canonical_byte
  simp only [verifier_digest_image,digest_encoder_returns]

/-- Total lane-selector correspondence; its digest check remains operational. -/
theorem output_lane_agreement (a : Array U32 8#usize) :
    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 a =
    mapDecoded id poolPoolV1PairForestAccountErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 a) := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1
    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1
  simp only [account_digest_agreement,first_byte_agreement,mapDecoded_outer]
  unfold poolPoolV1PairForestAccountErrorV1
  codec_walk

/-- A successful lane selector derives the canonicality required by the Pool digest inverse. -/
theorem lane_success_canonical (a : Array U32 8#usize) (lane : U8)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 a = .ok (.Ok lane)) :
    AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical a = .ok true := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 at h
  obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false => simp at h
  | true => exact tree_digest_pool_canonical a ((account_tree_digest_agreement a).symm.trans hb)

/-- Equality of the encoder's successful branch, through the actual loop combinator. -/
theorem afterstate_encode_transport
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (hv : AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ())) :
    AspisX2.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      (poolPoolV1PairVerifiedAfterstateV1 a) = .ok (.Ok (afterstateWire a)) := by
  have hp := afterstate_validation_transport a hv
  have he := congrArg (mapDecoded id poolPoolV1PairVerifierTransportErrorV1)
    (afterstate_encode_wire a hv)
  unfold AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1 at he
  rewrite [hv] at he
  simp only [Aeneas.Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    verifier_digest_image,frontier_loop_agreement,mapDecoded_outer,mapOuter_bind,mapOuter_ok,
    mapInner,id_eq] at he
  unfold AspisX2.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
  rewrite [hp]
  simp only [Aeneas.Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    poolPoolV1PairVerifiedAfterstateV1,digest_encoder_returns]
  refine Eq.trans ?_ he
  simp only [AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC,
    AspisX2.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC,
    AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION,
    AspisX2.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION,
    AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION,
    AspisX2.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION,
    AspisX1.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    AspisX2.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1.match_1,
    AspisX2.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1.match_1]
  repeat' (first | codec_reduce | codec_simp | codec_transport | codec_bind | codec_pure | codec_cases | codec_split | codec_pair)
  run_tac do
    let t ← Lean.Elab.Tactic.getMainTarget
    if let some (_,l,r) := t.eq? then
      Lean.logInfo m!"HEADS {l.getAppFn.constName?} {r.getAppFn.constName?}"
      if let some last := r.getAppArgs.back? then
        Lean.logInfo m!"ARGHEAD {last.getAppFn.constName?}"


open AspisX1 aspis_statement.pool_v1.pair_forest_terminal in
/-- The result validator derives its nonzero bindings and exact canonical output lane. -/
theorem result_validation_bindings (r : PoolV1PairForestTerminalResultV1)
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

/-- The successful verifier result validator implies the Pool result validator. -/
theorem result_validation_transport
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.validate_result r = .ok (.Ok ())) :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_result
      (poolPoolV1PairForestTerminalResultV1 r) = .ok (.Ok ()) := by
  obtain ⟨hm,hl,hn⟩ := result_validation_bindings r h
  obtain ⟨a,ha⟩ := result_validation_afterstate r h
  have hv := afterstate_encode_validated r.verified_afterstate a ha
  have he := afterstate_encode_transport r.verified_afterstate hv
  have hnp := output_lane_agreement r.nullifier
  rewrite [hn] at hnp
  simp only [mapDecoded,mapOuter_ok,mapInner,id_eq] at hnp
  unfold AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_result
  simp only [poolPoolV1PairForestTerminalResultV1,hm,hl,Bool.false_eq_true,ite_false,
    hnp,core.result.Result.map_err,Aeneas.Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    he,bne_self_eq_false]

#print axioms account_tree_digest_agreement
#print axioms account_digest_agreement
#print axioms first_byte_agreement
#print axioms output_lane_agreement
#print axioms lane_success_canonical
#print axioms afterstate_encode_transport
#print axioms result_validation_bindings
#print axioms result_validation_transport
end AspisRefine.Payment.Codecs
