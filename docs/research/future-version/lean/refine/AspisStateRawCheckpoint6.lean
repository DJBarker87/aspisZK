import AspisStateRawFrames6
import AspisStateRawWriteStage5

/-! AS8C creation-to-WRITE length join. All equations retain the actual
source log prefix; no created-length equality is a hypothesis. -/
noncomputable section
namespace AspisRefine.State.RawCheckpoint6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.State.RawPdaCopy5 AspisRefine.State.RawWriteStage5
open AspisRefine.State.RawRetained6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The absent-copy branch reads the physical SDK state. The present-copy
branch reads the refreshed CPI copy proved at its exact folded post-state. -/
theorem checkpoint_length6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (prep : processor.FreshPdaPreparationV1)
    (r a : processor.SolanaPoolCpiRuntimeV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (created : Option account_write.AccountCopyV1)
    (checkpoint : solana_account_info.AccountInfo)
    (input : Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok checkpoint)
    (rent : solana_rent.Rent) (len : Usize)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (creation : pair_forest.create_checkpoint_account_if_needed_v1 (logged solana) pool accounts
      plan prep (r,[]) = .ok (.Ok created,(a,calls)))
    (zeroed : pair_forest.checkpoint_zeroed_data_len_v1 pool checkpoint created rent = .ok (.Ok len)) :
    len.val = (fold u s v w before (calls.map Entry.pool) checkpoint.key).copied_data.deref.val.length := by
  cases created with
  | none =>
    have empty : calls = [] := by
      unfold pair_forest.create_checkpoint_account_if_needed_v1 at creation
      trace_steps creation
      all_goals
        have he := Result.ok_injective creation
        cases he
        rfl
    rw [empty]
    unfold pair_forest.checkpoint_zeroed_data_len_v1 at zeroed
    trace_steps zeroed
    all_goals exact account_data_length _ borrow checkpoint len (by assumption)
  | some copy =>
    unfold pair_forest.create_checkpoint_account_if_needed_v1 at creation
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at creation
    trace_steps creation
    all_goals
      try casesm* _ × _
      have he := Result.ok_injective creation
      cases he
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      have same : ∃ payer target system size seeds answer,
          Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok target ∧
          processor.create_or_allocate_pda_copy_v1 (logged solana) (r,[]) payer target system size pool seeds =
            .ok (answer,(a,calls)) ∧
          core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue copy) := by
        exact ⟨_,_,_,_,_,_,by assumption,by assumption,by assumption⟩
      obtain ⟨payer,target,system,size,seeds,answer,index,call,branch⟩ := same
      have answerEq : answer = .Ok copy := by
        cases answer with
        | Ok c =>
          have eq : c = copy := by simpa only [core.result.Result.Insts.CoreOpsTry.branch,Result.ok.injEq,
            core.ops.control_flow.ControlFlow.Continue.injEq] using branch
          exact congrArg core.result.Result.Ok eq
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
      rw [answerEq] at call
      have eq := Result.ok_injective (index.symm.trans input)
      subst target
      have copied := pda_copy_endpoint5 clone execute boundary u s v w visible before r a [] calls
        payer checkpoint system size pool seeds copy call
      unfold pair_forest.checkpoint_zeroed_data_len_v1 at zeroed
      trace_steps zeroed
      all_goals
        have he := Result.ok_injective zeroed
        cases he
        rw [copied]
        simp only [alloc.vec.Vec.len,alloc.vec.Vec.deref,Usize.ofNatCore_val_eq,Slice.from_val]

theorem checkpoint_master_frame6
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
    (plan : pair_forest.PlannedPairForestCheckpointAccountsV1) (prep : processor.FreshPdaPreparationV1)
    (r a : processor.SolanaPoolCpiRuntimeV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (created : Option account_write.AccountCopyV1)
    (h : pair_forest.create_checkpoint_account_if_needed_v1 (logged solana) pool accounts plan prep (r,[]) =
      .ok (.Ok created,(a,calls))) :
    ∀ master, Slice.index_usize accounts 0#usize = .ok master →
      fold u s v w before (calls.map Entry.pool) master.key = before master.key := by
  intro master hm
  unfold pair_forest.create_checkpoint_account_if_needed_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    have he := Result.ok_injective h
    cases he
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    first
    | solve | simp [fold]
    | have source : ∃ payer target system size seeds copy answer,
          processor.create_or_allocate_pda_copy_v1 (logged solana) (r,[]) payer target system size pool seeds =
            .ok (answer,(a,calls)) ∧
          core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue copy) ∧
          Slice.index_usize accounts 10#usize = .ok payer ∧
          Slice.index_usize accounts 9#usize = .ok target := by
        exact ⟨_,_,_,_,_,_,_,by assumption,by assumption,by
          simpa only [pair_forest.FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX] using
            (by assumption : Slice.index_usize accounts pair_forest.FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX = .ok _),by
          simpa only [pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX] using
            (by assumption : Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok _)⟩
      obtain ⟨payer,target,system,size,seeds,copy,answer,hc,hb,hp,ht⟩ := source
      rw [continued6 answer copy hb] at hc
      apply pda_copy_frame6 clone builders transfer u s v w ur sr execute boundary cr before r a [] calls
        payer target system size pool seeds copy hc master.key
      · exact unique_accounts_disjoint eqRow accounts unique 0#usize 10#usize master payer (by decide) hm hp
      · exact unique_accounts_disjoint eqRow accounts unique 0#usize 9#usize master target (by decide) hm ht

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @checkpoint_master_frame6
#print axioms checkpoint_master_frame6
#check @checkpoint_length6
#print axioms checkpoint_length6
end AspisRefine.State.RawCheckpoint6
end
