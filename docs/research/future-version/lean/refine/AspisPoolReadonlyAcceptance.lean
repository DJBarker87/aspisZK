import AspisPoolRuntimeAcceptance

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

/-- The transparent library byte clone preserves every byte, symbolically. -/
theorem byte_vector_copy (s : Slice U8) (v : alloc.vec.Vec U8)
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok v) : v.slice = s := by
  have hs := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (by intro x hx; rfl)
  rw [h] at hs
  simp only [WP.spec_ok] at hs
  exact hs.symm

variable (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : PoolV1PairForestTerminalRequestV1) (current_slot : U64)

/-- Complete readonly source dispatch: the actual model-codec bytes are sent
to a successful callee invocation with fresh, verifier-attributed return data. -/
theorem readonly_dispatch_codec_acceptance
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
        .ok (.Ok (some (selected,data))) := by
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
    obtain ⟨metas,infos,data,hinvoke⟩ := solana_runtime_acceptance invoke hboundary hpub plan
      proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint ()
      runtimeOut authenticated hruntime
    exact ⟨b,plan.selected_verifier,metas,infos,plan.request_bytes,data,hmodel,hdecode,by simpa only [Array.to_slice, Slice.from_val] using hbytes,hinvoke⟩

#print axioms byte_vector_copy
#print axioms readonly_dispatch_codec_acceptance
end AspisRefine.Pool
