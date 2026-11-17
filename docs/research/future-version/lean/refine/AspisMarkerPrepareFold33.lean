import AspisMarkerCpiFold33
import AspisPoolSeedCreationFrame
import AspisPoolHandlerExactCalls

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
  | create rt rt' copy amount i hi hc =>
    exact seed_trace_frame createMeta allocateMeta assignMeta transferMeta execute post unsignedPost
      unsignedFrame signedFrame copyFrame before payer account base system seed size owner seeds
      [] i (.create amount i hi) (by simp) copy (copyCall _ _ i hc)
  | allocate rt middle rt' copy a i ha hi hal hc =>
    exact seed_trace_frame createMeta allocateMeta assignMeta transferMeta execute post unsignedPost
      unsignedFrame signedFrame copyFrame before payer account base system seed size owner seeds
      [.signed a] i (.allocate a i ha hi) (by simpa using signedCall _ _ a hal) copy (copyCall _ _ i hc)
  | fundAllocate rt funded allocated rt' copy deficit t a i ht ha hi hf hal hc =>
    apply seed_trace_frame createMeta allocateMeta assignMeta transferMeta execute post unsignedPost
      unsignedFrame signedFrame copyFrame before payer account base system seed size owner seeds
      [.unsigned t,.signed a] i (.fundAllocate deficit t a i ht ha hi) ?_ copy (copyCall _ _ i hc)
    intro call hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact unsignedCall _ _ t hf
    · exact signedCall _ _ a hal

#print axioms seed_log_frame
end AspisRefine.State.MarkerFold33
end
