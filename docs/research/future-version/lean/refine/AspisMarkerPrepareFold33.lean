import AspisMarkerCpiFold33
import AspisPoolSeedCreationFrame
import AspisPoolHandlerExactCalls
import AspisPoolWriteKeyDisjoint
import AspisPoolCopiedDeltaPhysical

noncomputable section
namespace AspisRefine.State.MarkerFold33
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.State.MarkerSize32

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem seed_log_frame
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (post : SignedInvocationPostState) (unsignedPost : InvocationPostState)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame post)
    (copyFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute post)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (before : PhysicalAccountState)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (runtime after : processor.SolanaPoolCpiRuntimeV1) (copy : account_write.AccountCopyV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (trace : LoggedSeedCalls solana payer account base system seed size owner seeds runtime copy after calls) :
    ∀ key, key ≠ payer.key → key ≠ account.key →
      fold unsignedPost post verifier writePost before (calls.map Entry.pool) key = before key := by
  have copyCall : ∀ rt rt' i,
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1
        rt i (seedCreationInfos payer account base system) (seedCreationSeeds seeds) 1#usize =
          .ok (.Ok copy,rt') →
      execute i (seedCreationInfos payer account base system) (seedCreationSeeds seeds) 1#usize = .ok (.Ok copy) := by
    intro rt rt' i hc
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 at hc
    obtain ⟨r,hr,he⟩ := bind_ok_inv _ _ _ hc
    have he := congrArg Prod.fst (Result.ok_injective he)
    simp only at he
    rw [he,boundary] at hr
    exact hr
  have signedCall : ∀ rt rt' i,
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed
        rt i (seedCreationInfos payer account base system) (seedCreationSeeds seeds) = .ok (.Ok (),rt') →
      seedCpiSucceeded (seedCreationInfos payer account base system) (seedCreationSeeds seeds) (.signed i) := by
    intro rt rt' i hc
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed at hc
    obtain ⟨r,hr,he⟩ := bind_ok_inv _ _ _ hc
    have he := congrArg Prod.fst (Result.ok_injective he)
    simp only at he
    rw [he] at hr
    exact hr
  have unsignedCall : ∀ rt rt' i,
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke
        rt i (seedCreationInfos payer account base system) = .ok (.Ok (),rt') →
      seedCpiSucceeded (seedCreationInfos payer account base system) (seedCreationSeeds seeds) (.unsigned i) := by
    intro rt rt' i hc
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke at hc
    obtain ⟨r,hr,he⟩ := bind_ok_inv _ _ _ hc
    have he := congrArg Prod.fst (Result.ok_injective he)
    simp only at he
    rw [he] at hr
    exact hr
  cases trace with
  | create rt rt' amount i hi hc =>
    exact seed_trace_frame createMeta allocateMeta assignMeta transferMeta execute post unsignedPost
      unsignedFrame signedFrame copyFrame before payer account base system seed size owner seeds
      [] i (.create amount i hi) (by simp) copy (copyCall _ _ i hc)
  | allocate rt middle rt' a i ha hi hal hc =>
    exact seed_trace_frame createMeta allocateMeta assignMeta transferMeta execute post unsignedPost
      unsignedFrame signedFrame copyFrame before payer account base system seed size owner seeds
      [.signed a] i (.allocate a i ha hi) (by simpa using signedCall _ _ a hal) copy (copyCall _ _ i hc)
  | fundAllocate rt funded allocated rt' deficit t a i ht ha hi hf hal hc =>
    apply seed_trace_frame createMeta allocateMeta assignMeta transferMeta execute post unsignedPost
      unsignedFrame signedFrame copyFrame before payer account base system seed size owner seeds
      [.unsigned t,.signed a] i (.fundAllocate deficit t a i ht ha hi) ?_ copy (copyCall _ _ i hc)
    intro call hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact unsignedCall _ _ t hf
    · exact signedCall _ _ a hal

#print axioms seed_log_frame
/-- Both source branches establish length 208. The owner equation in the
existing-account branch remains an entry-metadata observation, made explicit
here rather than equating AccountInfo with an arbitrary physical state. -/
theorem marker_log_fields
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute signed)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged solana)
      (runtime,[]) program master seeds account payer system planned rent =
      .ok (.Ok (ready,created),(after,calls))) :
    let state := fold unsigned signed verifier writePost before (calls.map Entry.pool)
    (state account.key).copied_data.deref.val.length = 208 ∧
    (∀ n, created = some n → n.val = 208) ∧
    (created = none → state = before ∧ account.owner = program) ∧
    (created ≠ none → (state account.key).copied_owner = program) := by
  dsimp only
  cases hc : created with
  | none =>
    rw [hc] at h
    obtain ⟨_,hn | ⟨seed,copy,hcall,hcreated,rest⟩⟩ :=
      marker_creation_result (logged solana) (runtime,[]) (after,calls) program master
        account payer system seeds planned ready rent none h
    · have hl := congrArg Prod.snd hn.2
      dsimp only at hl
      rw [hl]
      have classifier := no_creation_recheck (logged solana) (runtime,[]) (after,calls)
        program master account payer system seeds planned ready rent h
      obtain ⟨owner,length⟩ := populated_account eqRow before borrow program account classifier
      exact ⟨length,by simp,fun _ => ⟨rfl,owner⟩,by simp⟩
    · cases hcreated
  | some n =>
    rw [hc] at h
    obtain ⟨owner,length,hn⟩ := created_marker_log_fields eqRow clone execute boundary
      unsigned signed verifier writePost visible before runtime after calls program master
      account payer system seeds planned ready rent n h
    exact ⟨length,fun m hm => (Option.some.inj hm) ▸ hn,by simp,fun _ => owner⟩

/-- The entire preparation log frames every key other than payer and marker. -/
theorem marker_log_frame
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (post : SignedInvocationPostState) (unsignedPost : InvocationPostState)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame post)
    (copyFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute post)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (before : PhysicalAccountState)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged solana)
      (runtime,[]) program master seeds account payer system planned rent =
      .ok (.Ok (ready,created),(after,calls))) :
    ∀ key, key ≠ payer.key → key ≠ account.key →
      fold unsignedPost post verifier writePost before (calls.map Entry.pool) key = before key := by
  obtain ⟨_,hn | ⟨seed,copy,hcall,rest⟩⟩ :=
    marker_creation_result (logged solana) (runtime,[]) (after,calls) program master
      account payer system seeds planned ready rent created h
  · have hl := congrArg Prod.snd hn.2
    dsimp only at hl
    rw [hl]
    exact fun _ _ _ => rfl
  · obtain ⟨recorded,he,trace⟩ := seed_creation_log solana clone payer account master system seed
      _ program seeds rent (runtime,[]) (after,calls) copy hcall
    simp only [List.nil_append] at he
    rw [he]
    exact seed_log_frame createMeta allocateMeta assignMeta transferMeta execute boundary post unsignedPost
      unsignedFrame signedFrame copyFrame verifier writePost before payer account master system seed
      _ program seeds runtime after copy recorded trace

#print axioms marker_log_fields
#print axioms marker_log_frame
/-- Source planning and uniqueness put every prefix account outside the
settlement writable set. Both absent and present plans are covered. -/
theorem settlement_prefix_frame
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (before : PhysicalAccountState)
    (r after : processor.SolanaPoolCpiRuntimeV1)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1)
    (plannerMaster settlementMaster : solana_account_info.AccountInfo)
    (start : Usize) (is_native : Bool) (rent : solana_rent.Rent)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (planned : pair_forest.plan_terminal_withdrawal_v1 program accounts plannerMaster inputs.master
      inputs.request start inputs.hints is_native rent = .ok (.Ok plan))
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged solana) (r,[]) accounts settlementMaster start plan =
      .ok (.Ok (),(after,calls))) :
    ∀ i account, i.val < start.val → Slice.index_usize accounts i = .ok account →
      fold u s v w before (calls.map Entry.pool) account.key = before account.key := by
  cases plan with
  | none =>
    rw [settlement_none] at h
    have he := congrArg (fun x => x.2.2) (Result.ok_injective h)
    dsimp only at he
    rw [← he]
    exact fun _ _ _ _ => rfl
  | some tp =>
    cases tp with
    | Native np =>
      have he := settlement_native_log solana r after [] calls accounts settlementMaster start np h
      have hcalls : calls = [] := congrArg Prod.snd he
      rw [hcalls]
      exact fun _ _ _ _ => rfl
    | Spl p =>
      have hnf := terminal_plan_not_native_of_spl _ _ _ _ _ _ _ _ _ _ planned
      subst hnf
      obtain ⟨_,pub,tokens,destination,vh,ht,hr,hd,hvh,identity⟩ :=
        terminal_plan_calls program accounts plannerMaster inputs.master inputs.request start inputs.hints rent p planned
      have writable := identity_plan_writable eqRow metas program plannerMaster.key destination
        inputs.master.identity tokens pub.amount (some vh) p identity
      obtain ⟨_,settleTokens,infos,back,poolBytes,a,b,settleRange,hInfos,hpoolBytes,hSourceCpi,delta⟩ :=
        settle_withdrawal_calls_exact (logged solana) (r,[]) (after,calls) accounts settlementMaster start p h
      obtain ⟨va,da,hva,hda,hvk,hdk⟩ := delta_account_keys eqRow settleTokens p _ _ delta
      have prefixKeys := layout_prefix_token_disjoint eqRow accounts settleTokens start
        (Usize.wrapping_add start 5#usize) va da unique settleRange hva hda
      rw [hvk,hdk] at prefixKeys
      intro i account hi ha
      obtain ⟨hv,hd⟩ := prefixKeys i account hi ha
      exact settlement_fold_frame execute boundary u s v w frame before r after accounts
        settlementMaster start p writable calls h account.key hv hd

#print axioms settlement_prefix_frame
end AspisRefine.State.MarkerFold33
end
