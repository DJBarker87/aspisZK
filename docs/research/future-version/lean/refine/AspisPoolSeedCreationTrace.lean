import AspisPoolMarkerCreationCalls
import contracts.S2TrustedSdkBorrow_poolAccountInfoClone

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- The four actual shared-cell clones supplied to every creation CPI. -/
def seedCreationInfos (payer account base system : solana_account_info.AccountInfo) :=
  Array.to_slice (Array.make 4#usize [payer,account,base,system])
def seedCreationSeeds (seeds : Slice (Slice U8)) :=
  Array.to_slice (Array.make 1#usize [seeds])

/-- A source trace, not a correctness premise. Constructors enumerate exactly
one create, allocate/assign, or fund/allocate/assign, retaining intermediate
runtime values. The final copy is always of passed account index one. -/
inductive SeedCreationCalls {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) : R → account_write.AccountCopyV1 → R → Prop
  | create (runtime out : R) (copy : account_write.AccountCopyV1)
      (amount : U64) (instruction : solana_instruction.Instruction)
      (builder : solana_system_interface.instruction.create_account_with_seed
        payer.key account.key base.key seed amount (UScalar.cast .U64 size) owner = .ok instruction)
      (call : inst.invoke_signed_copy_v1 runtime instruction
        (seedCreationInfos payer account base system) (seedCreationSeeds seeds) 1#usize =
        .ok (.Ok copy,out)) : SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out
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
      SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out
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
      SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out

/-- Successful seeded creation has one of the three source-ordered CPI traces;
errors in an earlier call cannot be skipped to reach the copied result. -/
theorem seed_creation_calls {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (runtime out : R) (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (rent : solana_rent.Rent) (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1 inst runtime payer account base
      seed system size owner seeds rent = .ok (.Ok copy,out)) :
    SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out := by
  unfold processor.create_or_allocate_with_seed_copy_with_rent_v1 at h
  pool_try
  rename_i amounts
  rcases amounts with ⟨required,current⟩
  obtain ⟨⟨p,bp⟩,hp,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨a,ba⟩,ha,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨b,bb⟩,hb,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨s,bs⟩,hs,h⟩ := bind_ok_inv _ _ _ h
  have ep := clone _ _ _ hp
  have ea := clone _ _ _ ha
  have eb := clone _ _ _ hb
  have es := clone _ _ _ hs
  subst p; subst a; subst b; subst s
  split at h
  · simp only [Aeneas.Std.lift,bind_ok] at h
    obtain ⟨instruction,hi,h⟩ := bind_ok_inv _ _ _ h
    exact .create runtime out copy required instruction hi h
  · simp only [Aeneas.Std.lift,bind_ok] at h
    split at h
    · obtain ⟨transfer,ht,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨⟨res,funded⟩,hf,h⟩ := bind_ok_inv _ _ _ h
      dsimp only [Aeneas.Std.uncurry] at h
      cases res with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok u =>
        cases u
        simp only [core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.lift,bind_ok] at h
        obtain ⟨allocate,ha,h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨⟨res,allocated⟩,hal,h⟩ := bind_ok_inv _ _ _ h
        dsimp only [Aeneas.Std.uncurry] at h
        cases res with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok u =>
          cases u
          simp only [core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.lift,bind_ok] at h
          obtain ⟨assign,has,h⟩ := bind_ok_inv _ _ _ h
          exact .fundAllocate runtime funded allocated out copy _ transfer allocate assign ht ha has hf hal h
    · obtain ⟨allocate,ha,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨⟨res,middle⟩,hal,h⟩ := bind_ok_inv _ _ _ h
      dsimp only [Aeneas.Std.uncurry] at h
      cases res with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok u =>
        cases u
        simp only [core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.lift,bind_ok] at h
        obtain ⟨assign,has,h⟩ := bind_ok_inv _ _ _ h
        exact .allocate runtime middle out copy allocate assign ha has hal h

#print axioms SeedCreationCalls
#print axioms seed_creation_calls
end AspisRefine.Pool
