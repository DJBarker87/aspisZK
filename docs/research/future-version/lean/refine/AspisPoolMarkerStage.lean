import AspisPoolMarkerCreationPhysical
import AspisPoolSeedCreationFrame

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Physical state of the actual marker stage; an execution witness, not a
handler-correctness assumption. Every invocation consumes its predecessor. -/
def MarkerStage (execute : SignedCopyOneSemantics) (post : SignedInvocationPostState)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (master marker payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (created : Option Usize)
    (before after : PhysicalAccountState) : Prop :=
  (created = none ∧ after = before) ∨
  ∃ seed copy priorCalls last,
    SeedCreationShape payer marker master seed
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      program priorCalls last ∧
    (∀ call ∈ priorCalls, seedCpiSucceeded (seedCreationInfos payer marker master system)
      (seedCreationSeeds seeds) call) ∧
    execute last (seedCreationInfos payer marker master system) (seedCreationSeeds seeds)
      1#usize = .ok (.Ok copy) ∧
    after = post last (seedCreationInfos payer marker master system) (seedCreationSeeds seeds)
      (priorCalls.foldl (seedCpiPost unsignedPost post (seedCreationInfos payer marker master system)
        (seedCreationSeeds seeds)) before)

theorem marker_stage_thread
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (post : SignedInvocationPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute post)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame post)
    (copyFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute post)
    (before : PhysicalAccountState)
    (runtime out : processor.SolanaPoolCpiRuntimeV1) (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      runtime program master seeds account payer system planned rent = .ok (.Ok (marker,created),out)) :
    ∃ after,
      MarkerStage execute post unsignedPost program master account payer system seeds created before after ∧
      (∀ key, key ≠ payer.key → key ≠ account.key → after key = before key) ∧
      (∀ n, created = some n → n.val = (after account.key).copied_data.deref.val.length) ∧
      (created = none → after = before) := by
  obtain ⟨_,hn | ⟨seed,copy,prior,last,shape,success,call,count,state,hc,shortcut⟩⟩ :=
    marker_creation_physical clone execute boundary post visible unsignedPost before runtime out program
      master account payer system seeds planned marker rent created h
  · refine ⟨before,Or.inl ⟨hn.1,rfl⟩,fun _ _ _ => rfl,?_,fun _ => rfl⟩
    intro n he
    rw [hn.1] at he
    cases he
  · refine ⟨_,Or.inr ⟨seed,copy,prior,last,shape,success,call,rfl⟩,?_,shortcut,?_⟩
    · exact seed_trace_frame createMeta allocateMeta assignMeta transferMeta execute post unsignedPost
        unsignedFrame signedFrame copyFrame before payer account master system seed _ program seeds
        prior last shape success copy call
    · intro hn
      rw [hn] at hc
      cases hc

#print axioms MarkerStage
#print axioms marker_stage_thread
end AspisRefine.Pool
