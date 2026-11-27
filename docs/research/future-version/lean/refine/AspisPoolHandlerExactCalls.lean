import AspisPoolHandlerSourceChecks
import AspisPoolWithdrawalSettle

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Literal signer seed slices from prepare_terminal_marker_v1. -/
def terminalMarkerSeeds (inputs : pair_forest.TerminalInputsV1) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
    Array.to_slice inputs.master.identity.asset_mint,
    Array.to_slice (Array.make 1#usize [inputs.master.bump])])

/-- Literal signer seed slices from settle_terminal_withdrawal_v1. -/
def terminalSettlementSeeds (poolBytes : Slice U8) (p : vault.LegacyWithdrawalTransferPlanV1) :
    Slice (Slice (Slice U8)) :=
  Array.to_slice (Array.make 1#usize [Array.to_slice (Array.make 3#usize
    [vault.POOL_V1_VAULT_AUTHORITY_SEED,poolBytes,Array.to_slice (Array.make 1#usize [p.authority_bump])])])

theorem prepare_terminal_creation_exact {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    ∃ master markerAccount payer system planned,
      Slice.index_usize accounts 0#usize = .ok master ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      Slice.index_usize accounts layout.payer_index = .ok payer ∧
      Slice.index_usize accounts layout.system_program_index = .ok system ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints = .ok (.Ok plan) ∧
      processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program master (terminalMarkerSeeds inputs)
        markerAccount payer system planned rent = .ok (.Ok (marker,created),runtimeOut) := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  obtain ⟨master,hm,h⟩ := bind_ok_inv _ _ _ h
  pool_try
  pool_take
  pool_take
  pool_try
  pool_take
  pool_take
  pool_take
  pool_take
  pool_try
  obtain ⟨res,hplan,h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok planned =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.lift,bind_ok] at h
    obtain ⟨⟨made,runtime1⟩,hmake,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases made with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok ready =>
      rcases ready with ⟨ready,createdLen⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      have hp := Result.ok_injective h
      have hr := congrArg Prod.snd hp
      have he := core.result.Result.Ok.inj (congrArg Prod.fst hp)
      cases he
      cases hr
      exact ⟨master,_,_,_,_,hm,by assumption,by assumption,by assumption,hplan,hmake⟩


theorem settle_withdrawal_calls_exact {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master start (some p) =
      .ok (.Ok (),runtimeOut)) :
    (Usize.wrapping_add start 5#usize).val = start.val + 5 ∧
    ∃ tokenAccounts infos back poolBytes v d,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        solana_account_info.AccountInfo) accounts
        {start := start, «end» := Usize.wrapping_add start 5#usize} = .ok tokenAccounts ∧
      vault.exact_withdrawal_transfer_account_infos_v1 tokenAccounts = .ok (.Ok infos,back) ∧
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok poolBytes ∧
      inst.invoke_signed_copy_two_v1 runtime p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p)
        0#usize 2#usize = .ok (.Ok (v,d),runtimeOut) ∧
      vault.validate_exact_withdrawal_delta_v1 tokenAccounts p
        v.copied_data.deref d.copied_data.deref = .ok (.Ok ()) := by
  unfold pair_forest.settle_terminal_withdrawal_v1 at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨tokens,htokens,h⟩ := bind_ok_inv _ _ _ h
  have nowrap := successful_range_add_no_wrap accounts tokens start 5#usize htokens
  obtain ⟨⟨res,back⟩,hinfo,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err e => simp at h
  | Ok infos =>
    obtain ⟨s,hs,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨result,rt⟩,hi,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases result with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok copies =>
      rcases copies with ⟨v,d⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨checked,hd,h⟩ := bind_ok_inv _ _ _ h
      cases checked with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        have hrt := congrArg Prod.snd (Result.ok_injective h)
        simp only at hrt
        subst rt
        exact ⟨by simpa using nowrap,tokens,infos,back,s,v,d,htokens,hinfo,hs,hi,hd⟩


#print axioms prepare_terminal_creation_exact
#print axioms settle_withdrawal_calls_exact
end AspisRefine.Pool
