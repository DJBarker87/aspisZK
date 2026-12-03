import AspisGenesisSysPrepare39
import AspisRolloverShape40

/-! Round 40. The preparation of the rollover next page when the page address already holds
lamports: the pre-funded branches of the emitted helper `create_or_allocate_pda_copy_v1` at the
rollover indices (payer 9, next page 3, System program 10, page number one in the seeds). The
branch conditions and the observations are those of `AspisGenesisSysPrepare39`
(`ObsCreateT40r`: `transfer`, `allocate`, `assign`, for `0 < L < required`; `ObsCreateA40r`:
`allocate`, `assign`, for `required ≤ L`). The deficit lemmas `deficit_ne39`, `deficit_zero39` and
`cast8256_39` are those of round 39. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40R
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix26 AspisRefine.BorrowFix30 AspisRefine.BorrowFix31
open AspisRefine.BorrowFix29 AspisRefine.BorrowFix39
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem amounts40r (fixed : Fixed10) (system nativeLoader : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (rentS : solana_rent.Rent) (m L : U64)
    (signer9 : (a 9).is_signer = true) (writable9 : (a 9).is_writable = true)
    (executable9 : (a 9).executable = false) (owner9 : (a 9).owner = system)
    (key10 : (a 10).key = system) (owner10 : (a 10).owner = nativeLoader)
    (executable10 : (a 10).executable = true) (signer10 : (a 10).is_signer = false)
    (writable10 : (a 10).is_writable = false) (owner3 : (a 3).owner = system)
    (empty : solana_account_info.AccountInfo.data_is_empty (a 3) = .ok true)
    (minimum : solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m)
    (lam : solana_account_info.AccountInfo.impl.lamports (a 3) = .ok L) :
    processor.fresh_account_creation_amounts_v1 (a 9) (a 9).owner (a 3) (a 10) 8256#usize rentS =
      .ok (.Ok (core.cmp.impls.OrdU64.max m 1#u64,L)) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold processor.fresh_account_creation_amounts_v1 processor.require_payer_owner_and_system_program_v1
  simp [empty,minimum,lam,systemId,nativeId,signer9,writable9,executable9,owner9,key10,owner10,executable10,
    signer10,writable10,owner3,eqRow,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

/-- Observations of the System leg when the page holds `L` lamports with `0 < L < required`:
Rent, emptiness and lamports of the page, the three clones, the three builders, the unsigned
`transfer` invocation, the signed `allocate` invocation and the signed `assign` invocation
with its copy. -/
def ObsCreateT40r (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rentS : solana_rent.Rent) (m L : U64) (ixT ixA ixG : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit) : Prop :=
  solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rentS) ∧
  solana_account_info.AccountInfo.data_is_empty (a 3) = .ok true ∧
  solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m ∧
  solana_account_info.AccountInfo.impl.lamports (a 3) = .ok L ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 9) = .ok (c0,b0) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (c1,b1) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 10) = .ok (c2,b2) ∧
  solana_system_interface.instruction.transfer (a 9).key (a 3).key
    (core.num.U64.saturating_sub (core.cmp.impls.OrdU64.max m 1#u64) L) = .ok ixT ∧
  solana_system_interface.instruction.allocate (a 3).key 8256#u64 = .ok ixA ∧
  solana_system_interface.instruction.assign (a 3).key pool = .ok ixG ∧
  solana_program.program.invoke ixT (SysSlice31 (a 9) (a 3) (a 10)) = .ok (.Ok ()) ∧
  solana_program.program.invoke_signed ixA (SysSlice31 (a 9) (a 3) (a 10)) (SignerSeeds30 seeds) = .ok (.Ok ()) ∧
  account_write.invoke_signed_copy_v1 ixG (SysSlice31 (a 9) (a 3) (a 10)) (SignerSeeds30 seeds) 1#usize =
    .ok (.Ok copy)

/-- Observations of the System leg when the page already holds `L ≥ required` lamports: no
transfer, the signed `allocate` and the signed `assign` with its copy. -/
def ObsCreateA40r (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rentS : solana_rent.Rent) (m L : U64) (ixA ixG : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit) : Prop :=
  solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rentS) ∧
  solana_account_info.AccountInfo.data_is_empty (a 3) = .ok true ∧
  solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m ∧
  solana_account_info.AccountInfo.impl.lamports (a 3) = .ok L ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 9) = .ok (c0,b0) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (c1,b1) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 10) = .ok (c2,b2) ∧
  solana_system_interface.instruction.allocate (a 3).key 8256#u64 = .ok ixA ∧
  solana_system_interface.instruction.assign (a 3).key pool = .ok ixG ∧
  solana_program.program.invoke_signed ixA (SysSlice31 (a 9) (a 3) (a 10)) (SignerSeeds30 seeds) = .ok (.Ok ()) ∧
  account_write.invoke_signed_copy_v1 ixG (SysSlice31 (a 9) (a 3) (a 10)) (SignerSeeds30 seeds) 1#usize =
    .ok (.Ok copy)

theorem create_or_allocate40rt
    (fixed : Fixed10) (pool system nativeLoader : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (rentS : solana_rent.Rent) (m L : U64) (ixT ixA ixG : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (signer9 : (a 9).is_signer = true) (writable9 : (a 9).is_writable = true)
    (executable9 : (a 9).executable = false) (owner9 : (a 9).owner = system)
    (key10 : (a 10).key = system) (owner10 : (a 10).owner = nativeLoader)
    (executable10 : (a 10).executable = true) (signer10 : (a 10).is_signer = false)
    (writable10 : (a 10).is_writable = false) (owner3 : (a 3).owner = system)
    (nonzero : L ≠ 0#u64) (below : L.val < (core.cmp.impls.OrdU64.max m 1#u64).val)
    (obs : ObsCreateT40r pool system a rentS m L ixT ixA ixG copy seeds c0 c1 c2 b0 b1 b2) :
    processor.create_or_allocate_pda_copy_v1 solana () (a 9) (a 3) (a 10) 8256#usize pool seeds =
      .ok (.Ok copy,()) := by
  obtain ⟨rentGet,empty,minimum,lam,cl0,cl1,cl2,bT,bA,bG,invT,invA,invG⟩ := obs
  have eq0 := cloneRow _ _ _ cl0
  have eq1 := cloneRow _ _ _ cl1
  have eq2 := cloneRow _ _ _ cl2
  subst c0 c1 c2
  simp only [SysSlice31,SignerSeeds30] at invT invA invG
  have amounts := amounts40r fixed system nativeLoader a systemId nativeId rentS m L signer9 writable9 executable9
    owner9 key10 owner10 executable10 signer10 writable10 owner3 empty minimum lam
  have dne := deficit_ne39 _ L below
  have dbne : (core.num.U64.saturating_sub (core.cmp.impls.OrdU64.max m 1#u64) L != 0#u64) = true :=
    bne_iff_ne.mpr dne
  have nz : (L = 0#u64) = False := eq_false nonzero
  unfold processor.create_or_allocate_pda_copy_v1
  simp [rentGet,amounts,cl0,cl1,cl2,bT,bA,bG,cast8256_39,nz,dbne,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1,
    invT,invA,invG]
  done

theorem create_or_allocate40ra
    (fixed : Fixed10) (pool system nativeLoader : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (rentS : solana_rent.Rent) (m L : U64) (ixA ixG : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (signer9 : (a 9).is_signer = true) (writable9 : (a 9).is_writable = true)
    (executable9 : (a 9).executable = false) (owner9 : (a 9).owner = system)
    (key10 : (a 10).key = system) (owner10 : (a 10).owner = nativeLoader)
    (executable10 : (a 10).executable = true) (signer10 : (a 10).is_signer = false)
    (writable10 : (a 10).is_writable = false) (owner3 : (a 3).owner = system)
    (nonzero : L ≠ 0#u64) (enough : (core.cmp.impls.OrdU64.max m 1#u64).val ≤ L.val)
    (obs : ObsCreateA40r pool system a rentS m L ixA ixG copy seeds c0 c1 c2 b0 b1 b2) :
    processor.create_or_allocate_pda_copy_v1 solana () (a 9) (a 3) (a 10) 8256#usize pool seeds =
      .ok (.Ok copy,()) := by
  obtain ⟨rentGet,empty,minimum,lam,cl0,cl1,cl2,bA,bG,invA,invG⟩ := obs
  have eq0 := cloneRow _ _ _ cl0
  have eq1 := cloneRow _ _ _ cl1
  have eq2 := cloneRow _ _ _ cl2
  subst c0 c1 c2
  simp only [SysSlice31,SignerSeeds30] at invA invG
  have amounts := amounts40r fixed system nativeLoader a systemId nativeId rentS m L signer9 writable9 executable9
    owner9 key10 owner10 executable10 signer10 writable10 owner3 empty minimum lam
  have dz := deficit_zero39 _ L enough
  have nz : (L = 0#u64) = False := eq_false nonzero
  unfold processor.create_or_allocate_pda_copy_v1
  simp [rentGet,amounts,cl0,cl1,cl2,bA,bG,cast8256_39,nz,dz,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1,
    invA,invG]
  done


theorem prepare_rollover40rt (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (bump : U8) (laneBytes : Array U8 32#usize)
    (rent rentS : solana_rent.Rent) (lam m L : U64) (ixT ixA ixG : solana_instruction.Instruction)
    (c0 c1 c2 : solana_account_info.AccountInfo) (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (key10 : (raw 10).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes)
    (exempt : solana_rent.Rent.is_exempt rent lam 8256#usize = .ok true)
    (nonzero : L ≠ 0#u64) (below : L.val < (core.cmp.impls.OrdU64.max m 1#u64).val)
    (obs : ObsCreateT40r pool system (Accounts30 pool token loader system nativeLoader raw) rentS m L ixT ixA ixG
      (CreatedPage30 pool lam) (SeedsBump30 laneBytes 1#u64 bump) c0 c1 c2 b0 b1 b2) :
    let a := Accounts30 pool token loader system nativeLoader raw
    pair_forest.prepare_deposit_writable_page_v1 solana pool (Entry30 a) (a 1) (a 2)
      (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 bump) false 4#usize rent () = .ok (.Ok (3#usize,some 8256#usize,none),()) := by
  dsimp only
  have asRef := fixed.2.2.2.2.2.2.2.2.1 (raw 1).key laneBytes keyBytes
  have payer := payer30 fixed pool token loader system nativeLoader raw key10 systemId nativeId
  have create := create_or_allocate40rt fixed pool system nativeLoader (Accounts30 pool token loader system nativeLoader raw)
    systemId nativeId cloneRow rentS m L ixT ixA ixG (CreatedPage30 pool lam) (SeedsBump30 laneBytes 1#u64 bump) c0 c1 c2 b0 b1 b2
    (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30])
    (by simp [Accounts30])
    (by simp [Accounts30,key10]) (by simp [Accounts30]) (by simp [Accounts30])
    (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30])
    nonzero below obs
  have required := require_copy30 fixed pool (Accounts30 pool token loader system nativeLoader raw 3) lam rent
    (by simp [Accounts30]) (by simp [Accounts30]) exempt
  have size := page_size3
  have len := createdPage_len30 pool lam
  unfold pair_forest.prepare_deposit_writable_page_v1 pair_forest.prepare_fresh_deposit_page_v1
  simp only [SeedsBump30] at create
  simp only [Bool.false_eq_true,ite_false,entry30_next,entry30_payer,entry30_system,payer,preparation_eq30,keys30,asRef,size,create,required,len,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,ite_true,if_true]
  simp [required,len,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]


theorem prepare_rollover40ra (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (bump : U8) (laneBytes : Array U8 32#usize)
    (rent rentS : solana_rent.Rent) (lam m L : U64) (ixA ixG : solana_instruction.Instruction)
    (c0 c1 c2 : solana_account_info.AccountInfo) (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (key10 : (raw 10).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes)
    (exempt : solana_rent.Rent.is_exempt rent lam 8256#usize = .ok true)
    (nonzero : L ≠ 0#u64) (enough : (core.cmp.impls.OrdU64.max m 1#u64).val ≤ L.val)
    (obs : ObsCreateA40r pool system (Accounts30 pool token loader system nativeLoader raw) rentS m L ixA ixG
      (CreatedPage30 pool lam) (SeedsBump30 laneBytes 1#u64 bump) c0 c1 c2 b0 b1 b2) :
    let a := Accounts30 pool token loader system nativeLoader raw
    pair_forest.prepare_deposit_writable_page_v1 solana pool (Entry30 a) (a 1) (a 2)
      (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 bump) false 4#usize rent () = .ok (.Ok (3#usize,some 8256#usize,none),()) := by
  dsimp only
  have asRef := fixed.2.2.2.2.2.2.2.2.1 (raw 1).key laneBytes keyBytes
  have payer := payer30 fixed pool token loader system nativeLoader raw key10 systemId nativeId
  have create := create_or_allocate40ra fixed pool system nativeLoader (Accounts30 pool token loader system nativeLoader raw)
    systemId nativeId cloneRow rentS m L ixA ixG (CreatedPage30 pool lam) (SeedsBump30 laneBytes 1#u64 bump) c0 c1 c2 b0 b1 b2
    (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30])
    (by simp [Accounts30])
    (by simp [Accounts30,key10]) (by simp [Accounts30]) (by simp [Accounts30])
    (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30])
    nonzero enough obs
  have required := require_copy30 fixed pool (Accounts30 pool token loader system nativeLoader raw 3) lam rent
    (by simp [Accounts30]) (by simp [Accounts30]) exempt
  have size := page_size3
  have len := createdPage_len30 pool lam
  unfold pair_forest.prepare_deposit_writable_page_v1 pair_forest.prepare_fresh_deposit_page_v1
  simp only [SeedsBump30] at create
  simp only [Bool.false_eq_true,ite_false,entry30_next,entry30_payer,entry30_system,payer,preparation_eq30,keys30,asRef,size,create,required,len,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,ite_true,if_true]
  simp [required,len,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]


#print axioms amounts40r
#print axioms create_or_allocate40rt
#print axioms create_or_allocate40ra
#print axioms prepare_rollover40rt
#print axioms prepare_rollover40ra
end AspisRefine.BorrowFix40R
end
