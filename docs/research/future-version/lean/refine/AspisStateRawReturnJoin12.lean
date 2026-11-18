import AspisStateRawReturn12

noncomputable section
namespace AspisRefine.State.RawNullifier12
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open aspis_statement.pool_v1.pair_forest_terminal
theorem solana_decoded12
    (invoke : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (runtime runtimeOut : pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1)
    (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      plan proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime =
        .ok (.Ok authenticated,runtimeOut)) :
    ∃ metas infos data,
      invoke {program_id := plan.selected_verifier, accounts := metas, data := plan.request_bytes}
        infos none = .ok (.Ok (some (plan.selected_verifier,data))) ∧
      decode_pool_v1_pair_forest_terminal_result_v1 data.slice = .ok (.Ok authenticated.value) := by
  obtain ⟨metas,infos,program,data,nextRuntime,hinvoke,hne,hd⟩ :=
    runtime_decoded12 _ plan proof master checkpoint lane registry_accounts
      verifier_program verifier_checkpoint runtime runtimeOut authenticated h
  have heq : program = plan.selected_verifier := by
    by_contra hnot
    unfold AspisContracts.SdkTypeModels.poolPubkeyEq at hpub
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      hpub, hnot] at hne
  subst program
  unfold pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1 at hinvoke
  obtain ⟨r,hr,hpair⟩ := bind_ok_inv _ _ _ hinvoke
  have hp := congrArg Prod.fst (Result.ok_injective hpair)
  simp only at hp
  rw [hp] at hr
  unfold AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData at hboundary
  exact ⟨metas,infos,data,by simpa only [hboundary] using hr,hd⟩

variable (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : PoolV1PairForestTerminalRequestV1) (current_slot : U64)

/-- Complete readonly source dispatch: the actual model-codec bytes are sent
to a successful callee invocation with fresh, verifier-attributed return data. -/
theorem dispatch_decoded12
    (invoke : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 pool_program
      master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint
      request current_slot = .ok (.Ok authenticated)) :
    ∃ (b : Array U8 320#usize) (selected : solana_pubkey.Pubkey)
      (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
      (infos : Slice solana_account_info.AccountInfo) (sent data : alloc.vec.Vec U8),
      payoutEncode request (requestPayout request) = some b ∧
      payoutDecode b = some (requestPayout request) ∧
      sent.slice.val = b.val ∧
      invoke {program_id := selected, accounts := metas, data := sent} infos none =
        .ok (.Ok (some (selected,data))) ∧
      decode_pool_v1_pair_forest_terminal_result_v1 data.slice = .ok (.Ok authenticated.value) := by
  unfold pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 at h
  obtain ⟨r,hplan,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨⟨returned,runtimeOut⟩,hruntime,h⟩ := bind_ok_inv _ _ _ h
    try dsimp only [Aeneas.Std.uncurry] at h
    have he : returned = .Ok authenticated := Result.ok_injective h
    rw [he] at hruntime
    obtain ⟨b,hencode,hcopy⟩ := plan_encodes_request pool_program master checkpoint lane policy
      registry_accounts verifier_program proof verifier_checkpoint request current_slot plan hplan
    have hmodel := (payout_encode_source request b).mpr hencode
    have hdecode := payout_codec_p1 hne request _ _ hmodel
    have hbytes := congrArg Slice.val (byte_vector_copy _ _ hcopy)
    obtain ⟨metas,infos,data,hinvoke,hdResult⟩ := solana_decoded12 invoke hboundary hpub plan
      proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint ()
      runtimeOut authenticated hruntime
    exact ⟨b,plan.selected_verifier,metas,infos,plan.request_bytes,data,hmodel,hdecode,by simpa only [Array.to_slice, Slice.from_val] using hbytes,hinvoke,hdResult⟩

theorem terminal_decoded12
    (invoke : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (current_slot : U64) (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (h : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program_id accounts inputs layout current_slot host = .ok (.Ok verified,hostOut)) :
    terminalRangesNoWrap layout ∧
    ∃ (b : Array U8 320#usize) (selected : solana_pubkey.Pubkey)
      (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
      (infos : Slice solana_account_info.AccountInfo) (sent data : alloc.vec.Vec U8)
      (common : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
      (statement : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1),
      payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
      payoutDecode b = some (requestPayout inputs.request) ∧
      sent.slice.val = b.val ∧
      invoke {program_id := selected, accounts := metas, data := sent} infos none =
        .ok (.Ok (some (selected,data))) ∧
      terminalStatement common inputs.request.public = .ok statement ∧
      aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
        statement verified.authenticated.value = .ok (.Ok ()) ∧
      decode_pool_v1_pair_forest_terminal_result_v1 data.slice = .ok (.Ok verified.authenticated.value) := by
  obtain ⟨hwrap,master,checkpoint,lane,registry,verifier,proof,verifierCheckpoint,
      authenticated,hm,hc,hl,hhost,hcheck,hauth⟩ :=
    verify_terminal_calls _ program_id accounts inputs layout current_slot host hostOut verified h
  unfold pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify at hhost
  obtain ⟨r,hdispatch,hpair⟩ := bind_ok_inv _ _ _ hhost
  have he := congrArg Prod.fst (Result.ok_injective hpair)
  simp only at he
  rw [he] at hdispatch
  obtain ⟨b,selected,metas,infos,sent,data,hencode,hdecode,hbytes,hinvoke,hdResult⟩ :=
    dispatch_decoded12 program_id master checkpoint lane inputs.master.verifier_policy
      registry verifier proof verifierCheckpoint inputs.request current_slot invoke hboundary hpub hne
      authenticated hdispatch
  obtain ⟨common,statement,hcommon,hstatement,hresult⟩ :=
    authenticated_result_calls master.key checkpoint.key lane.key inputs.master inputs.checkpoint
      inputs.lane inputs.output_lane inputs.request authenticated.value hcheck
  refine ⟨hwrap,b,selected,metas,infos,sent,data,common,statement,
    hencode,hdecode,hbytes,hinvoke,hstatement,?_,?_⟩
  · rw [hauth]; exact hresult
  · rw [hauth]; exact hdResult


set_option pp.fullNames true
set_option pp.piBinderNames true
#check @solana_decoded12
#check @dispatch_decoded12
#check @terminal_decoded12
#print axioms solana_decoded12
#print axioms dispatch_decoded12
#print axioms terminal_decoded12
end AspisRefine.State.RawNullifier12
end
