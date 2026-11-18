import AspisStateRawFrames6
import AspisVaultWriteDeposit6
import AspisStateTokenLogs9
noncomputable section
namespace AspisRefine.State.RawDeposit6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawRetained6 AspisRefine.State.RawPdaCopy5
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem prepared_copy_length6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane current : solana_account_info.AccountInfo)
    (mode : pair_forest.PairForestDepositPageModeV1) (rent : solana_rent.Rent)
    (r a : processor.SolanaPoolCpiRuntimeV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (writable : Usize) (created : Option Usize)
    (currentIndex : Slice.index_usize accounts 2#usize = .ok current)
    (h : pair_forest.prepare_deposit_writable_page_v1 (logged solana) pool accounts lane current mode rent
      (r,[]) = .ok (.Ok (writable,created),(a,calls))) :
    ∀ n, created = some n → ∀ target, Slice.index_usize accounts writable = .ok target →
      n.val = (fold u s v w before (calls.map Entry.pool) target.key).copied_data.deref.val.length := by
  intro n hn target ht
  cases mode <;> unfold pair_forest.prepare_deposit_writable_page_v1 at h
  all_goals trace_steps h
  all_goals try casesm* _ × _
  all_goals
    have he := Result.ok_injective h
    cases he
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    first
    | solve | cases hn
    | try simp only [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX] at ht
      have call : ∃ payer account system size seeds copy answer index,
          processor.create_or_allocate_pda_copy_v1 (logged solana) (r,[]) payer account system size pool seeds =
            .ok (answer,(a,calls)) ∧
          core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue copy) ∧
          Slice.index_usize accounts index = .ok account ∧
          Slice.index_usize accounts index = .ok target ∧
          n = alloc.vec.Vec.len copy.copied_data := by
        first
        | exact ⟨_,current,_,_,_,_,_,2#usize,by assumption,by assumption,currentIndex,ht,(Option.some.inj hn).symm⟩
        | exact ⟨_,_,_,_,_,_,_,3#usize,by assumption,by assumption,by assumption,ht,(Option.some.inj hn).symm⟩
      obtain ⟨payer,account,system,size,seeds,copy,answer,index,hc,hb,ha,htarget,hlen⟩ := call
      rw [continued6 answer copy hb] at hc
      have same : account = target := Result.ok_injective (ha.symm.trans htarget)
      subst target
      have copied := pda_copy_endpoint5 clone execute boundary u s v w visible before r a [] calls
        payer account system size pool seeds copy hc
      rw [copied,hlen]
      simp only [alloc.vec.Vec.len,alloc.vec.Vec.deref,Usize.ofNatCore_val_eq,Slice.from_val]

theorem prepared_frame6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (lane current : solana_account_info.AccountInfo)
    (mode : pair_forest.PairForestDepositPageModeV1) (rent : solana_rent.Rent)
    (r a : processor.SolanaPoolCpiRuntimeV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (writable : Usize) (created : Option Usize)
    (currentIndex : Slice.index_usize accounts 2#usize = .ok current)
    (h : pair_forest.prepare_deposit_writable_page_v1 (logged solana) pool accounts lane current mode rent
      (r,[]) = .ok (.Ok (writable,created),(a,calls))) :
    (∀ i account, i.val < 2 → Slice.index_usize accounts i = .ok account →
      fold u s v w before (calls.map Entry.pool) account.key = before account.key) ∧
    (created = none → calls = []) := by
  cases mode <;> unfold pair_forest.prepare_deposit_writable_page_v1 at h
  all_goals trace_steps h
  all_goals try casesm* _ × _
  all_goals
    have he := Result.ok_injective h
    cases he
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    first
    | solve | simp [fold]
    | have call : ∃ payer target system size seeds copy answer pi ti,
          Slice.index_usize accounts pi = .ok payer ∧ 8 ≤ pi.val ∧
          Slice.index_usize accounts ti = .ok target ∧ 2 ≤ ti.val ∧
          processor.create_or_allocate_pda_copy_v1 (logged solana) (r,[]) payer target system size pool seeds =
            .ok (answer,(a,calls)) ∧
          core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue copy) := by
        first
        | exact ⟨_,current,_,_,_,_,_,8#usize,2#usize,by assumption,by decide,currentIndex,by decide,by assumption,by assumption⟩
        | exact ⟨_,_,_,_,_,_,_,9#usize,3#usize,by assumption,by decide,by assumption,by decide,by assumption,by assumption⟩
      obtain ⟨payer,target,system,size,seeds,copy,answer,pi,ti,hp,hpi,ht,hti,hc,hb⟩ := call
      rw [continued6 answer copy hb] at hc
      refine ⟨?_,by intro impossible; cases impossible⟩
      intro i account hi ha
      apply pda_copy_frame6 clone builders transfer u s v w ur sr execute boundary cr before r a [] calls
        payer target system size pool seeds copy hc account.key
      · exact unique_accounts_disjoint eqRow accounts unique i pi account payer
          (fun eq => by have := congrArg UScalar.val eq; omega) ha hp
      · exact unique_accounts_disjoint eqRow accounts unique i ti account target
          (fun eq => by have := congrArg UScalar.val eq; omega) ha ht

/-- Deposit planning proves the writable-set exclusion of every account
strictly before token_start. This does not assume a page/Token disjointness. -/
theorem deposit_plan_prefix6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (plan : vault.LegacyDepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count = .ok (.Ok plan)) :
    ∀ i account, i.val < start.val → Slice.index_usize accounts i = .ok account →
      ¬ instructionWritable plan.instruction account.key := by
  unfold pair_forest.plan_deposit_transfer_v1 at h
  accepted_steps h
  all_goals
    unit_successes6
    accepted_steps h
    obtain ⟨source,target,hs,ht,_,_,hw⟩ := deposit_plan_tokens9 metas _ _ _ _ _ _ h
    obtain ⟨hsv,hsroot⟩ := range_account_index accounts _ start _ 1#usize source (by assumption) hs
    obtain ⟨htv,htroot⟩ := range_account_index accounts _ start _ 3#usize target (by assumption) ht
    intro i account hi ha writable
    have unique : processor.require_unique_accounts accounts = .ok (.Ok ()) := by assumption
    rcases (hw account.key).mp writable with same | same
    · exact unique_accounts_disjoint eqRow accounts unique i (Usize.wrapping_add start 1#usize) account source
        (fun eq => by have eqv := congrArg UScalar.val eq; scalar_tac) ha hsroot same
    · exact unique_accounts_disjoint eqRow accounts unique i (Usize.wrapping_add start 3#usize) account target
        (fun eq => by have eqv := congrArg UScalar.val eq; scalar_tac) ha htroot same

theorem deposit_plan_unique6
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (plan : vault.LegacyDepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count = .ok (.Ok plan)) :
    processor.require_unique_accounts accounts = .ok (.Ok ()) := by
  unfold pair_forest.plan_deposit_transfer_v1 at h
  accepted_steps h
  all_goals
    unit_successes6
    assumption

theorem selected_page_prefix6
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (la current : solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (sequence : U64) (mode : pair_forest.PairForestDepositPageModeV1) (start count : Usize)
    (h : pair_forest.select_deposit_page_mode_v1 pool accounts la current lane sequence = .ok (.Ok (mode,start,count))) :
    (selected_deposit_page mode).val < start.val ∧ 2 ≤ start.val := by
  unfold pair_forest.select_deposit_page_mode_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    have he := Result.ok_injective h
    cases he
    simp only [selected_deposit_page,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX,UScalar.ofNatCore_val_eq]
    decide

/-- The actual settlement log's physical frame, with its initial prefix
retained and its unsigned copy-two call derived from source success. -/
theorem deposit_settlement_frame6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (frame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (plan : vault.LegacyDepositTransferPlanV1)
    (planned : pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count = .ok (.Ok plan))
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : settle_deposit_transfer_v1Trace solana r accounts start plan initial = .ok ((.Ok (),a),out)) :
    ∀ i account, i.val < start.val → Slice.index_usize accounts i = .ok account →
      fold u s v w before out account.key = fold u s v w before initial account.key := by
  obtain ⟨mint,source,authority,target,program,sa,va,_,_,call,logEq⟩ :=
    deposit_computed_token_indices9 clone solana r a accounts start plan initial out h
  intro i account hi ha
  rw [logEq]
  simp only [fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
  exact frame.2 _ _ _ _ _ _ _ (raw_invoke_copy_two_v16 _ _ _ _ _ _ _ call)
    account.key (deposit_plan_prefix6 eqRow metas pool accounts inputs start count plan planned i account hi ha)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_plan_unique6
#print axioms deposit_plan_unique6
#check @selected_page_prefix6
#print axioms selected_page_prefix6
#check @prepared_frame6
#print axioms prepared_frame6
#check @prepared_copy_length6
#check @deposit_plan_prefix6
#check @deposit_settlement_frame6
#print axioms prepared_copy_length6
#print axioms deposit_plan_prefix6
#print axioms deposit_settlement_frame6
end AspisRefine.State.RawDeposit6
end
