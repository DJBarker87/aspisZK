import AspisStateTokenExtraction9
import AspisPoolHandlerExactCalls
import AspisPoolLoggedCalls28

/-! Status: target not yet established. Computed transfer CPI occurrences.
EntryOwner8 and RuntimeAtomic6 are named UNADOPTED hypotheses, unused here. -/
noncomputable section
namespace AspisRefine.State.Fold9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30

theorem deposit_infos_order9
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (accounts : Slice solana_account_info.AccountInfo)
    (infos : Array solana_account_info.AccountInfo 5#usize) (back)
    (h : vault.exact_transfer_account_infos_v1 accounts = .ok (.Ok infos,back)) :
    ∃ mint source authority target program,
      Slice.index_usize accounts 0#usize = .ok mint ∧
      Slice.index_usize accounts 1#usize = .ok source ∧
      Slice.index_usize accounts 2#usize = .ok authority ∧
      Slice.index_usize accounts 3#usize = .ok target ∧
      Slice.index_usize accounts 4#usize = .ok program ∧
      infos = Array.make 5#usize [source,mint,target,authority,program] := by
  unfold vault.exact_transfer_account_infos_v1 at h
  obtain ⟨⟨res,bk⟩,hf,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err e => simp at h
  | Ok five =>
    obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨v',bv⟩,hcv,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases clone v v' bv hcv
    obtain ⟨m,hm,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨m',bm⟩,hcm,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases clone m m' bm hcm
    obtain ⟨d,hd,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨d',bd⟩,hcd,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases clone d d' bd hcd
    obtain ⟨a,ha,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨a',ba⟩,hca,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases clone a a' ba hca
    obtain ⟨t,ht,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨t',bt⟩,hct,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases clone t t' bt hct
    have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
    exact ⟨m,v,a,d,t,hm,hv,ha,hd,ht,he.symm⟩


/-- Exact deposit runtime call, including source-relative range and copy indices. -/
theorem deposit_calls_exact9 {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey) (runtime runtimeOut : R)
    (accounts : Slice solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : pair_forest.settle_deposit_transfer_v1 inst program runtime accounts start (.Spl p) = .ok (.Ok (),runtimeOut)) :
    ∃ tokens infos back source vaultAccount,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        solana_account_info.AccountInfo) accounts
        {start := start, «end» := Usize.wrapping_add start 5#usize} = .ok tokens ∧
      vault.exact_transfer_account_infos_v1 tokens = .ok (.Ok infos,back) ∧
      inst.invoke_copy_two_v1 runtime p.instruction (Array.to_slice infos) 0#usize 2#usize =
        .ok (.Ok (source,vaultAccount),runtimeOut) := by
  unfold pair_forest.settle_deposit_transfer_v1 at h
  simp only [Aeneas.Std.lift,bind_ok] at h
  obtain ⟨tokens,htokens,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨res,back⟩,hinfo,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err e => simp at h
  | Ok infos =>
    obtain ⟨⟨result,rt⟩,hi,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases result with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok copies =>
      rcases copies with ⟨source,vaultAccount⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨checked,hd,h⟩ := bind_ok_inv _ _ _ h
      have hrt := congrArg Prod.snd (Result.ok_injective h)
      simp only at hrt
      subst rt
      exact ⟨tokens,infos,back,source,vaultAccount,htokens,hinfo,hi⟩

/-- The actual round-5 computed deposit suffix has one CPI, with both
writable token AccountInfos linked back to the root's account positions. -/
theorem deposit_computed_token_indices9 {R : Type}
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey) (r after : R)
    (accounts : Slice solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyDepositTransferPlanV1) (initial out : List (Entry R))
    (computed : Log5.settle_deposit_transfer_v1Trace inst program r accounts start (.Spl p) initial =
      .ok ((.Ok (),after),out)) :
    ∃ mint source authority vaultAccount program' sourceAfter vaultAfter,
      Slice.index_usize accounts (Usize.wrapping_add start 1#usize) = .ok source ∧
      Slice.index_usize accounts (Usize.wrapping_add start 3#usize) = .ok vaultAccount ∧
      inst.invoke_copy_two_v1 r p.instruction
        (Array.to_slice (Array.make 5#usize [source,mint,vaultAccount,authority,program']))
        0#usize 2#usize = .ok (.Ok (sourceAfter,vaultAfter),after) ∧
      out = initial ++ [.pool (.invoke_copy_two_v1 r after p.instruction
        (Array.to_slice (Array.make 5#usize [source,mint,vaultAccount,authority,program']))
        0#usize 2#usize (.Ok (sourceAfter,vaultAfter)))] := by
  unfold Log5.settle_deposit_transfer_v1Trace at computed
  obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.pool initial out _ after computed
  obtain ⟨tokens,infos,back,sa,va,hr,hi,call⟩ := deposit_calls_exact9 (logged inst) program (r,[]) (after,calls) accounts start p hc
  obtain ⟨m,s,a,v,t,hm,hs,ha,hv,ht,he⟩ := deposit_infos_order9 clone tokens infos back hi
  subst infos
  dsimp only [logged] at call
  obtain ⟨raw,log⟩ := appendCall_inv r after [] calls _ _ _ call
  have hsRoot := (range_account_index accounts tokens start _ 1#usize s hr hs).2
  have hvRoot := (range_account_index accounts tokens start _ 3#usize v hr hv).2
  refine ⟨m,s,a,v,t,sa,va,hsRoot,hvRoot,raw,?_⟩
  simpa only [log,List.nil_append,List.map_cons,List.map_nil] using hl

/-- The actual round-30 terminal settlement suffix has one signed CPI. Its
writable infos are positions 0 and 2, from token-slice positions 1 and 2. -/
theorem withdrawal_computed_token_indices9 {R : Type}
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (inst : processor.PoolCpiRuntimeV1 R) (r after : R)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (p : vault.LegacyWithdrawalTransferPlanV1) (initial out : List (Entry R))
    (computed : settleTrace inst r accounts master start (some (.Spl p)) initial = .ok ((.Ok (),after),out)) :
    ∃ mint vaultAccount destination authority program poolBytes vaultAfter destAfter,
      Slice.index_usize accounts (Usize.wrapping_add start 1#usize) = .ok vaultAccount ∧
      Slice.index_usize accounts (Usize.wrapping_add start 2#usize) = .ok destination ∧
      inst.invoke_signed_copy_two_v1 r p.instruction
        (Array.to_slice (Array.make 5#usize [vaultAccount,mint,destination,authority,program]))
        (terminalSettlementSeeds poolBytes p) 0#usize 2#usize = .ok (.Ok (vaultAfter,destAfter),after) ∧
      out = initial ++ [.pool (.invoke_signed_copy_two_v1 r after p.instruction
        (Array.to_slice (Array.make 5#usize [vaultAccount,mint,destination,authority,program]))
        (terminalSettlementSeeds poolBytes p) 0#usize 2#usize (.Ok (vaultAfter,destAfter)))] := by
  unfold settleTrace at computed
  obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.pool initial out _ after computed
  obtain ⟨_,tokens,infos,back,poolBytes,va,da,hr,hi,hbytes,call,_⟩ :=
    settle_withdrawal_calls_exact (logged inst) (r,[]) (after,calls) accounts master start p hc
  obtain ⟨m,v,d,a,t,hm,hv,hd,ha,ht,he⟩ := withdrawal_infos_order clone tokens infos back hi
  subst infos
  dsimp only [logged] at call
  obtain ⟨raw,log⟩ := appendCall_inv r after [] calls _ _ _ call
  have hvRoot := (range_account_index accounts tokens start _ 1#usize v hr hv).2
  have hdRoot := (range_account_index accounts tokens start _ 2#usize d hr hd).2
  refine ⟨m,v,d,a,t,poolBytes,va,da,hvRoot,hdRoot,raw,?_⟩
  simpa only [log,List.nil_append,List.map_cons,List.map_nil] using hl

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_computed_token_indices9
#check @withdrawal_computed_token_indices9
#print axioms deposit_infos_order9
#print axioms deposit_calls_exact9
#print axioms deposit_computed_token_indices9
#print axioms withdrawal_computed_token_indices9
end AspisRefine.State.Fold9
end
