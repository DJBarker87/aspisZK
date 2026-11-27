import AspisPoolSeedCreationPhysical
import contracts.SdkInstructionBuilders_createWithSeedWritable
import contracts.SdkInstructionBuilders_allocateWithSeedWritable
import contracts.SdkInstructionBuilders_assignWithSeedWritable
import contracts.SdkInstructionBuilders_transferWritable
import contracts.RuntimeCpi_poolInvokeUnsignedFrame
import contracts.RuntimeCpi_poolInvokeSignedFrame

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Every call of a seeded creation leaves every key except payer and marker
unchanged. All writable sets are derived from the exact source builders.
The state fed to each runtime row is its source predecessor, not entry state. -/
theorem seed_trace_frame
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics) (post : SignedInvocationPostState)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame post)
    (copyFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute post)
    (before : PhysicalAccountState)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (priorCalls : List SeedCpi) (last : solana_instruction.Instruction)
    (shape : SeedCreationShape payer account base seed size owner priorCalls last)
    (success : ∀ call ∈ priorCalls, seedCpiSucceeded (seedCreationInfos payer account base system)
      (seedCreationSeeds seeds) call)
    (copy : account_write.AccountCopyV1)
    (lastCall : execute last (seedCreationInfos payer account base system) (seedCreationSeeds seeds)
      1#usize = .ok (.Ok copy)) :
    ∀ key, key ≠ payer.key → key ≠ account.key →
      post last (seedCreationInfos payer account base system) (seedCreationSeeds seeds)
        (priorCalls.foldl (seedCpiPost unsignedPost post (seedCreationInfos payer account base system)
          (seedCreationSeeds seeds)) before) key = before key := by
  intro key notPayer notAccount
  cases shape with
  | create amount i hi =>
    exact copyFrame _ _ _ _ _ _ lastCall key (fun hw => by
      rcases createMeta _ _ _ _ _ _ _ _ hi key hw with he | he
      · exact notPayer he
      · exact notAccount he)
  | allocate a i ha hi =>
    have hnA : ¬ instructionWritable a key := fun hw => notAccount (allocateMeta _ _ _ _ _ _ ha key hw)
    have hnI : ¬ instructionWritable last key := fun hw => notAccount (assignMeta _ _ _ _ _ hi key hw)
    have callA := success (.signed a) (by simp)
    have first := signedFrame _ _ _ before callA key hnA
    have last := copyFrame _ _ _ _ _
      (post a (seedCreationInfos payer account base system) (seedCreationSeeds seeds) before) lastCall key hnI
    exact last.trans first
  | fundAllocate amount t a i ht ha hi =>
    have hnT : ¬ instructionWritable t key := by
      intro hw
      rcases transferMeta _ _ _ _ ht key hw with he | he
      · exact notPayer he
      · exact notAccount he
    have hnA : ¬ instructionWritable a key := fun hw => notAccount (allocateMeta _ _ _ _ _ _ ha key hw)
    have hnI : ¬ instructionWritable last key := fun hw => notAccount (assignMeta _ _ _ _ _ hi key hw)
    have callT := success (.unsigned t) (by simp)
    have callA := success (.signed a) (by simp)
    have first := unsignedFrame _ _ before callT key hnT
    have second := signedFrame _ _ _ (unsignedPost t (seedCreationInfos payer account base system) before) callA key hnA
    have last := copyFrame _ _ _ _ _
      (post a (seedCreationInfos payer account base system) (seedCreationSeeds seeds)
        (unsignedPost t (seedCreationInfos payer account base system) before)) lastCall key hnI
    exact last.trans (second.trans first)

#print axioms seed_trace_frame
end AspisRefine.Pool
