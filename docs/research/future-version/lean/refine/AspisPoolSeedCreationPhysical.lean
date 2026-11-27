import AspisPoolSeedCreationTrace
import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

inductive SeedCpi where
  | unsigned (instruction : solana_instruction.Instruction)
  | signed (instruction : solana_instruction.Instruction)

def seedCpiSucceeded (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) : SeedCpi → Prop
  | .unsigned i => solana_program.program.invoke i infos = .ok (.Ok ())
  | .signed i => solana_program.program.invoke_signed i infos seeds = .ok (.Ok ())

def seedCpiPost (unsignedPost : solana_instruction.Instruction →
    Slice solana_account_info.AccountInfo → PhysicalAccountState → PhysicalAccountState)
    (signedPost : SignedInvocationPostState)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (before : PhysicalAccountState) : SeedCpi → PhysicalAccountState
  | .unsigned i => unsignedPost i infos before
  | .signed i => signedPost i infos seeds before

/-- Builders determine the exact source priorCalls and final copied instruction.
The last instruction is create-with-seed or assign-with-seed; a funding
transfer, if present, precedes allocation. -/
inductive SeedCreationShape (payer account base : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey) :
    List SeedCpi → solana_instruction.Instruction → Prop
  | create (amount : U64) (i : solana_instruction.Instruction)
      (h : solana_system_interface.instruction.create_account_with_seed
        payer.key account.key base.key seed amount (UScalar.cast .U64 size) owner = .ok i) :
      SeedCreationShape payer account base seed size owner [] i
  | allocate (a i : solana_instruction.Instruction)
      (ha : solana_system_interface.instruction.allocate_with_seed account.key base.key seed
        (UScalar.cast .U64 size) owner = .ok a)
      (hi : solana_system_interface.instruction.assign_with_seed account.key base.key seed owner = .ok i) :
      SeedCreationShape payer account base seed size owner [.signed a] i
  | fundAllocate (amount : U64) (t a i : solana_instruction.Instruction)
      (ht : solana_system_interface.instruction.transfer payer.key account.key amount = .ok t)
      (ha : solana_system_interface.instruction.allocate_with_seed account.key base.key seed
        (UScalar.cast .U64 size) owner = .ok a)
      (hi : solana_system_interface.instruction.assign_with_seed account.key base.key seed owner = .ok i) :
      SeedCreationShape payer account base seed size owner [.unsigned t,.signed a] i

/-- Refreshed marker copy at the end of the actual seeded-creation trace.
The fold feeds each successful call's post-state into the following call;
copyOneState is applied only to the final invocation on that predecessor.
No initial-snapshot contract is instantiated at intermediate states. -/
theorem seed_creation_physical
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (post : SignedInvocationPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute post)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (before : PhysicalAccountState)
    (runtime out : processor.SolanaPoolCpiRuntimeV1)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (rent : solana_rent.Rent) (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      runtime payer account base seed system size owner seeds rent = .ok (.Ok copy,out)) :
    ∃ priorCalls last,
      SeedCreationShape payer account base seed size owner priorCalls last ∧
      (∀ call ∈ priorCalls, seedCpiSucceeded (seedCreationInfos payer account base system)
        (seedCreationSeeds seeds) call) ∧
      execute last (seedCreationInfos payer account base system) (seedCreationSeeds seeds)
        1#usize = .ok (.Ok copy) ∧
      priorCalls.length ≤ 2 ∧
      post last (seedCreationInfos payer account base system) (seedCreationSeeds seeds)
        (priorCalls.foldl (seedCpiPost unsignedPost post (seedCreationInfos payer account base system)
          (seedCreationSeeds seeds)) before) account.key = copy := by
  have trace := seed_creation_calls _ clone runtime out payer account base system seed size owner seeds rent copy h
  have index : Slice.index_usize (seedCreationInfos payer account base system) 1#usize = .ok account := by
    simp [seedCreationInfos,Array.to_slice,Array.make,Slice.index_usize,Slice.from_val]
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
    have call := copyCall _ _ i hc
    exact ⟨[],i,.create amount i hi,by simp,call,by simp,
      visible _ _ _ _ _ _ _ call index⟩
  | allocate rt middle rt' a i ha hi hal hc =>
    have call := copyCall _ _ i hc
    exact ⟨[.signed a],i,.allocate a i ha hi,
      by simpa using signedCall _ _ a hal,call,by simp,visible _ _ _ _ _ _ _ call index⟩
  | fundAllocate rt funded allocated rt' deficit t a i ht ha hi hf hal hc =>
    have call := copyCall _ _ i hc
    refine ⟨[.unsigned t,.signed a],i,.fundAllocate deficit t a i ht ha hi,?_,call,by simp,
      visible _ _ _ _ _ _ _ call index⟩
    intro call hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact unsignedCall _ _ t hf
    · exact signedCall _ _ a hal

#print axioms seed_creation_physical
end AspisRefine.Pool
