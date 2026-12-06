import AspisRolloverSelect30
import AspisGenesisPrepare28

/-! Round 30. The preparation of the next page in the rollover: the payer and
System-program precheck on indices 9 and 10, then `create_or_allocate_pda_copy_v1`
on the System-owned empty page with zero lamports (one `create_account` call
through `invoke_signed_copy_v1`), then `require_program_owned_zeroed_copy_v1` on
the returned copy. Every external is an observation; the copy is the symbolic
created page (program-owned, 8256 zero bytes). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix26
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The page after `create_account`: program-owned, 8256 zero bytes. -/
def CreatedPage30 (pool : solana_pubkey.Pubkey) (lam : U64) : account_write.AccountCopyV1 :=
  ⟨pool,lam,⟨Array.to_slice (zeroBytes3 8256#usize)⟩⟩

@[simp] theorem created_owner30 (pool : solana_pubkey.Pubkey) (lam : U64) :
    (CreatedPage30 pool lam).copied_owner = pool := rfl
@[simp] theorem created_lamports30 (pool : solana_pubkey.Pubkey) (lam : U64) :
    (CreatedPage30 pool lam).copied_lamports = lam := rfl

/-- The signer seeds built by the preparation: page seed, lane key, page number
bytes, bump. -/
def SeedsBump30 (laneBytes : Array U8 32#usize) (pn : U64) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    Array.to_slice laneBytes,Array.to_slice (core.num.U64.to_le_bytes pn),
    Array.to_slice (Array.make 1#usize [bump])])

def SignerSeeds30 (seeds : Slice (Slice U8)) : Slice (Slice (Slice U8)) :=
  Array.to_slice (Array.make 1#usize [seeds])

/-- The three infos passed to the System call (payer, page, System program). -/
def SysSlice30 (a : Nat → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Array.to_slice (Array.make 3#usize [a 9,a 3,a 10])

theorem sysSlice30_eq (a : Nat → solana_account_info.AccountInfo) :
    SysSlice30 a = SystemInfos26 (layout26 .rollover) a := by
  apply Slice.ext
  simp [-List.reduceReplicate,SysSlice30,SystemInfos26,layout26,Array.to_slice,Array.make]

theorem createdPage_len30 (pool : solana_pubkey.Pubkey) (lam : U64) :
    alloc.vec.Vec.len (CreatedPage30 pool lam).copied_data = 8256#usize := by
  apply UScalar.eq_of_val_eq
  simp [-List.reduceReplicate,CreatedPage30,alloc.vec.Vec.len,alloc.vec.Vec.val,zeroBytes3,Array.repeat,Array.to_slice]

theorem createdPage_zero30 (pool : solana_pubkey.Pubkey) (lam : U64) :
    history.page_bytes_are_zero (alloc.vec.Vec.deref (CreatedPage30 pool lam).copied_data) = .ok true := by
  have : alloc.vec.Vec.deref (CreatedPage30 pool lam).copied_data = Array.to_slice (zeroBytes3 8256#usize) := by
    apply Slice.ext
    simp [-List.reduceReplicate,CreatedPage30,alloc.vec.Vec.deref,alloc.vec.Vec.val,zeroBytes3,Array.repeat,Array.to_slice]
  rw [this]
  exact page_zero3 _

/-- The payer (index 9) and System program (index 10) pass the emitted precheck. -/
theorem payer30 (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (key : (raw 10).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader) :
    processor.require_payer_and_system_program (Accounts30 pool token loader system nativeLoader raw 9)
      (Accounts30 pool token loader system nativeLoader raw 10) = .ok (.Ok ()) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [processor.require_payer_and_system_program,Accounts30,systemId,nativeId,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,eqRow,key,lift,bind_tc_eq]

/-- Observations of the System leg: sysvar Rent, minimum balance, emptiness and
zero lamports of the page, the three clones, the `create_account` builder and the
signed invocation with its copy. -/
def ObsCreate30 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rentS : solana_rent.Rent) (m : U64) (ix : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit) : Prop :=
  solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rentS) ∧
  solana_account_info.AccountInfo.data_is_empty (a 3) = .ok true ∧
  solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m ∧
  solana_account_info.AccountInfo.impl.lamports (a 3) = .ok 0#u64 ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 9) = .ok (c0,b0) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (c1,b1) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 10) = .ok (c2,b2) ∧
  solana_system_interface.instruction.create_account (a 9).key (a 3).key
    (core.cmp.impls.OrdU64.max m 1#u64) 8256#u64 pool = .ok ix ∧
  account_write.invoke_signed_copy_v1 ix (SysSlice30 a) (SignerSeeds30 seeds) 1#usize = .ok (.Ok copy)

theorem create_or_allocate30
    (fixed : Fixed10) (pool system nativeLoader : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (rentS : solana_rent.Rent) (m : U64) (ix : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (signer9 : (a 9).is_signer = true) (writable9 : (a 9).is_writable = true)
    (executable9 : (a 9).executable = false) (owner9 : (a 9).owner = system)
    (key10 : (a 10).key = system) (owner10 : (a 10).owner = nativeLoader)
    (executable10 : (a 10).executable = true) (signer10 : (a 10).is_signer = false)
    (writable10 : (a 10).is_writable = false) (owner3 : (a 3).owner = system)
    (obs : ObsCreate30 pool system a rentS m ix copy seeds c0 c1 c2 b0 b1 b2) :
    processor.create_or_allocate_pda_copy_v1 solana () (a 9) (a 3) (a 10) 8256#usize pool seeds =
      .ok (.Ok copy,()) := by
  obtain ⟨rentGet,empty,minimum,lam,cl0,cl1,cl2,builder,invoke⟩ := obs
  have eq0 := cloneRow _ _ _ cl0
  have eq1 := cloneRow _ _ _ cl1
  have eq2 := cloneRow _ _ _ cl2
  subst c0 c1 c2
  simp only [SysSlice30,SignerSeeds30] at invoke
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have cast : UScalar.cast .U64 (8256#usize) = 8256#u64 := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
    decide
  unfold processor.create_or_allocate_pda_copy_v1 processor.fresh_account_creation_amounts_v1
    processor.require_payer_owner_and_system_program_v1
  simp [rentGet,empty,minimum,lam,cl0,cl1,cl2,builder,cast,systemId,nativeId,signer9,writable9,executable9,
    owner9,key10,owner10,executable10,signer10,writable10,owner3,eqRow,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1,
    invoke]
  done

theorem require_copy30 (fixed : Fixed10) (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (lam : U64) (rent : solana_rent.Rent)
    (writable : info.is_writable = true) (executable : info.executable = false)
    (exempt : solana_rent.Rent.is_exempt rent lam 8256#usize = .ok true) :
    pair_forest.require_program_owned_zeroed_copy_v1 info (CreatedPage30 pool lam) pool 8256#usize rent =
      .ok (.Ok ()) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have len := createdPage_len30 pool lam
  have zero := createdPage_zero30 pool lam
  unfold pair_forest.require_program_owned_zeroed_copy_v1 history.require_program_account_owner_v1
  simp [len,zero,writable,executable,exempt,eqRow,core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

theorem preparation_eq30 :
    processor.FreshPdaPreparationV1.Insts.CoreCmpPartialEqFreshPdaPreparationV1.eq
      .CreateOrAllocateSystemOwned .CreateOrAllocateSystemOwned = .ok true := by
  simp [processor.FreshPdaPreparationV1.Insts.CoreCmpPartialEqFreshPdaPreparationV1.eq,
    processor.FreshPdaPreparationV1.read_discriminant]

theorem prepare_rollover30 (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (bump : U8) (laneBytes : Array U8 32#usize)
    (rent rentS : solana_rent.Rent) (lam m : U64) (ix : solana_instruction.Instruction)
    (c0 c1 c2 : solana_account_info.AccountInfo) (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (key10 : (raw 10).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes)
    (exempt : solana_rent.Rent.is_exempt rent lam 8256#usize = .ok true)
    (obs : ObsCreate30 pool system (Accounts30 pool token loader system nativeLoader raw) rentS m ix
      (CreatedPage30 pool lam) (SeedsBump30 laneBytes 1#u64 bump) c0 c1 c2 b0 b1 b2) :
    let a := Accounts30 pool token loader system nativeLoader raw
    pair_forest.prepare_deposit_writable_page_v1 solana pool (Entry30 a) (a 1) (a 2)
      (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 bump) false 4#usize rent () = .ok (.Ok (3#usize,some 8256#usize,none),()) := by
  dsimp only
  have asRef := fixed.2.2.2.2.2.2.2.2.1 (raw 1).key laneBytes keyBytes
  have payer := payer30 fixed pool token loader system nativeLoader raw key10 systemId nativeId
  have create := create_or_allocate30 fixed pool system nativeLoader (Accounts30 pool token loader system nativeLoader raw)
    systemId nativeId cloneRow rentS m ix (CreatedPage30 pool lam) (SeedsBump30 laneBytes 1#u64 bump) c0 c1 c2 b0 b1 b2
    (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30])
    (by simp [Accounts30,key10]) (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30])
    (by simp [Accounts30]) (by simp [Accounts30]) obs
  have required := require_copy30 fixed pool (Accounts30 pool token loader system nativeLoader raw 3) lam rent
    (by simp [Accounts30]) (by simp [Accounts30]) exempt
  have size := page_size3
  have len := createdPage_len30 pool lam
  unfold pair_forest.prepare_deposit_writable_page_v1 pair_forest.prepare_fresh_deposit_page_v1
  simp only [SeedsBump30] at create
  simp only [Bool.false_eq_true,ite_false,entry30_next,entry30_payer,entry30_system,payer,preparation_eq30,keys30,asRef,size,create,required,len,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,ite_true,if_true]
  simp [required,len,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms create_or_allocate30
#print axioms require_copy30
#print axioms prepare_rollover30
#print axioms payer30

end AspisRefine.BorrowFix30
end
