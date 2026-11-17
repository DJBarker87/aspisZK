import AspisPoolLoggedCalls28

namespace AspisRefine.Pool.Logged28
open Aeneas Aeneas.Std AspisX2

/-- Exact creation alternatives, with source builder/call equations and an
ordered record for each external invocation. Intermediate R states are retained. -/
inductive LoggedSeedCalls {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) : R → account_write.AccountCopyV1 → R → List (CallRecord R) → Prop
  | create (runtime out : R) (copy : account_write.AccountCopyV1)
      (amount : U64) (instruction : solana_instruction.Instruction)
      (builder : solana_system_interface.instruction.create_account_with_seed
        payer.key account.key base.key seed amount (UScalar.cast .U64 size) owner = .ok instruction)
      (call : inst.invoke_signed_copy_v1 runtime instruction
        (seedCreationInfos payer account base system) (seedCreationSeeds seeds) 1#usize =
        .ok (.Ok copy,out)) : LoggedSeedCalls inst payer account base system seed size owner seeds runtime copy out
        [.invoke_signed_copy_v1 runtime out instruction (seedCreationInfos payer account base system) (seedCreationSeeds seeds) 1#usize (.Ok copy)]
  | allocate (runtime middle out : R) (copy : account_write.AccountCopyV1)
      (allocate assign : solana_instruction.Instruction)
      (allocateBuilder : solana_system_interface.instruction.allocate_with_seed
        account.key base.key seed (UScalar.cast .U64 size) owner = .ok allocate)
      (assignBuilder : solana_system_interface.instruction.assign_with_seed
        account.key base.key seed owner = .ok assign)
      (allocateCall : inst.invoke_signed runtime allocate
        (seedCreationInfos payer account base system) (seedCreationSeeds seeds) = .ok (.Ok (),middle))
      (assignCall : inst.invoke_signed_copy_v1 middle assign
        (seedCreationInfos payer account base system) (seedCreationSeeds seeds) 1#usize = .ok (.Ok copy,out)) :
      LoggedSeedCalls inst payer account base system seed size owner seeds runtime copy out
        [.invoke_signed runtime middle allocate (seedCreationInfos payer account base system) (seedCreationSeeds seeds) (.Ok ()),
          .invoke_signed_copy_v1 middle out assign (seedCreationInfos payer account base system) (seedCreationSeeds seeds) 1#usize (.Ok copy)]
  | fundAllocate (runtime funded allocated out : R) (copy : account_write.AccountCopyV1)
      (deficit : U64) (transfer allocate assign : solana_instruction.Instruction)
      (transferBuilder : solana_system_interface.instruction.transfer payer.key account.key deficit = .ok transfer)
      (allocateBuilder : solana_system_interface.instruction.allocate_with_seed
        account.key base.key seed (UScalar.cast .U64 size) owner = .ok allocate)
      (assignBuilder : solana_system_interface.instruction.assign_with_seed
        account.key base.key seed owner = .ok assign)
      (transferCall : inst.invoke runtime transfer (seedCreationInfos payer account base system) = .ok (.Ok (),funded))
      (allocateCall : inst.invoke_signed funded allocate
        (seedCreationInfos payer account base system) (seedCreationSeeds seeds) = .ok (.Ok (),allocated))
      (assignCall : inst.invoke_signed_copy_v1 allocated assign
        (seedCreationInfos payer account base system) (seedCreationSeeds seeds) 1#usize = .ok (.Ok copy,out)) :
      LoggedSeedCalls inst payer account base system seed size owner seeds runtime copy out
        [.invoke runtime funded transfer (seedCreationInfos payer account base system) (.Ok ()),
          .invoke_signed funded allocated allocate (seedCreationInfos payer account base system) (seedCreationSeeds seeds) (.Ok ()),
          .invoke_signed_copy_v1 allocated out assign (seedCreationInfos payer account base system) (seedCreationSeeds seeds) 1#usize (.Ok copy)]


theorem seed_trace_log {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (initial final : R × List (CallRecord R))
    (copy : account_write.AccountCopyV1)
    (trace : SeedCreationCalls (logged inst) payer account base system seed size owner seeds initial copy final) :
    ∃ calls, final.2 = initial.2 ++ calls ∧
      LoggedSeedCalls inst payer account base system seed size owner seeds initial.1 copy final.1 calls := by
  cases trace with
  | create runtime out amount instruction builder call =>
    trace_state
    rcases runtime with ⟨r,l⟩
    rcases out with ⟨s,o⟩
    dsimp only [logged] at call
    obtain ⟨hc,hl⟩ := appendCall_inv r s l o _ _ _ call
    exact ⟨_,hl,.create r s copy amount instruction builder hc⟩
  | allocate runtime middle out allocate assign ab sb ac sc =>
    trace_state
    rcases runtime with ⟨r,l⟩
    rcases middle with ⟨m,lm⟩
    rcases out with ⟨s,o⟩
    dsimp only [logged] at ac sc
    obtain ⟨ha,hl⟩ := appendCall_inv r m l lm _ _ _ ac
    obtain ⟨hs,ho⟩ := appendCall_inv m s lm o _ _ _ sc
    refine ⟨_,?_,.allocate r m s copy allocate assign ab sb ha hs⟩
    simp only [ho,hl,List.append_assoc,List.singleton_append,List.nil_append]
  | fundAllocate runtime funded allocated out deficit transfer allocate assign tb ab sb tc ac sc =>
    trace_state
    rcases runtime with ⟨r,l⟩
    rcases funded with ⟨f,lf⟩
    rcases allocated with ⟨a,la⟩
    rcases out with ⟨s,o⟩
    dsimp only [logged] at tc ac sc
    obtain ⟨ht,hlf⟩ := appendCall_inv r f l lf _ _ _ tc
    obtain ⟨ha,hla⟩ := appendCall_inv f a lf la _ _ _ ac
    obtain ⟨hs,ho⟩ := appendCall_inv a s la o _ _ _ sc
    refine ⟨_,?_,.fundAllocate r f a s copy deficit transfer allocate assign tb ab sb ht ha hs⟩
    simp only [ho,hla,hlf,List.append_assoc,List.singleton_append,List.nil_append]

/-- The clone contract is exactly the existing row used by seed_creation_calls;
logging/simulation itself needs no such contract. -/
theorem seed_creation_log {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (rent : solana_rent.Rent)
    (initial final : R × List (CallRecord R)) (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) initial
      payer account base seed system size owner seeds rent = .ok (.Ok copy,final)) :
    ∃ calls, final.2 = initial.2 ++ calls ∧
      LoggedSeedCalls inst payer account base system seed size owner seeds initial.1 copy final.1 calls := by
  exact seed_trace_log inst payer account base system seed size owner seeds initial final copy
    (seed_creation_calls (logged inst) clone initial final payer account base system seed size owner seeds rent copy h)

#print axioms seed_trace_log
#print axioms seed_creation_log
end AspisRefine.Pool.Logged28
