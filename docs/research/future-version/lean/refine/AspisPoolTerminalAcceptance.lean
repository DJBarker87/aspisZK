import AspisPoolTerminalVerify
import AspisPoolReadonlyAcceptance

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Concrete Pool source-to-codec/operational-acceptance join. A successful
terminal verification sends exactly the bytes of its model-codec request,
receives verifier-attributed data from this invocation after the boundary's
clear, and validates the result against this same request's payment. -/
theorem terminal_codec_acceptance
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
        statement verified.authenticated.value = .ok (.Ok ()) := by
  obtain ⟨hwrap,master,checkpoint,lane,registry,verifier,proof,verifierCheckpoint,
      authenticated,hm,hc,hl,hhost,hcheck,hauth⟩ :=
    verify_terminal_calls _ program_id accounts inputs layout current_slot host hostOut verified h
  unfold pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify at hhost
  obtain ⟨r,hdispatch,hpair⟩ := bind_ok_inv _ _ _ hhost
  have he := congrArg Prod.fst (Result.ok_injective hpair)
  simp only at he
  rw [he] at hdispatch
  obtain ⟨b,selected,metas,infos,sent,data,hencode,hdecode,hbytes,hinvoke⟩ :=
    readonly_dispatch_codec_acceptance program_id master checkpoint lane inputs.master.verifier_policy
      registry verifier proof verifierCheckpoint inputs.request current_slot invoke hboundary hpub hne
      authenticated hdispatch
  obtain ⟨common,statement,hcommon,hstatement,hresult⟩ :=
    authenticated_result_calls master.key checkpoint.key lane.key inputs.master inputs.checkpoint
      inputs.lane inputs.output_lane inputs.request authenticated.value hcheck
  refine ⟨hwrap,b,selected,metas,infos,sent,data,common,statement,
    hencode,hdecode,hbytes,hinvoke,hstatement,?_⟩
  rw [hauth]
  exact hresult

#print axioms terminal_codec_acceptance
end AspisRefine.Pool
