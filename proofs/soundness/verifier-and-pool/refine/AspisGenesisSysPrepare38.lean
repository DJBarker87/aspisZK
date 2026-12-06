import AspisGenesisSysSelect38

/-! Round 38. The preparation of the genesis page: the payer and System-program precheck
on indices 8 and 9, then `create_or_allocate_pda_copy_v1` on the System-owned empty page
with zero lamports (one `create_account` call through `invoke_signed_copy_v1`), then
`require_program_owned_zeroed_copy_v1` on the returned copy. It is the same emitted helper
as on the rollover path, at other indices. Every external is an observation; the copy is the
symbolic created page `CreatedPage30` (program-owned, 8256 zero bytes). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix26 AspisRefine.BorrowFix30 AspisRefine.BorrowFix31
open AspisRefine.BorrowFix29
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The payer (index 8) and System program (index 9) pass the emitted precheck. -/
theorem payer38 (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (key : (raw 9).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader) :
    processor.require_payer_and_system_program (Accounts38 pool token loader system nativeLoader raw 8)
      (Accounts38 pool token loader system nativeLoader raw 9) = .ok (.Ok ()) := by
  rw [accounts38_ne pool token loader system nativeLoader raw 8 (by decide),
    accounts38_ne pool token loader system nativeLoader raw 9 (by decide)]
  exact payer28 fixed pool token loader system nativeLoader raw key systemId nativeId

/-- Observations of the System leg: sysvar Rent, minimum balance, emptiness and zero
lamports of the page, the three clones, the `create_account` builder and the signed
invocation with its copy. -/
def ObsCreate38 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rentS : solana_rent.Rent) (m : U64) (ix : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit) : Prop :=
  solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rentS) ∧
  solana_account_info.AccountInfo.data_is_empty (a 2) = .ok true ∧
  solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m ∧
  solana_account_info.AccountInfo.impl.lamports (a 2) = .ok 0#u64 ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 8) = .ok (c0,b0) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 2) = .ok (c1,b1) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 9) = .ok (c2,b2) ∧
  solana_system_interface.instruction.create_account (a 8).key (a 2).key
    (core.cmp.impls.OrdU64.max m 1#u64) 8256#u64 pool = .ok ix ∧
  account_write.invoke_signed_copy_v1 ix (SysSlice31 (a 8) (a 2) (a 9)) (SignerSeeds30 seeds) 1#usize =
    .ok (.Ok copy)

theorem create_or_allocate38
    (fixed : Fixed10) (pool system nativeLoader : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (rentS : solana_rent.Rent) (m : U64) (ix : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (signer8 : (a 8).is_signer = true) (writable8 : (a 8).is_writable = true)
    (executable8 : (a 8).executable = false) (owner8 : (a 8).owner = system)
    (key9 : (a 9).key = system) (owner9 : (a 9).owner = nativeLoader)
    (executable9 : (a 9).executable = true) (signer9 : (a 9).is_signer = false)
    (writable9 : (a 9).is_writable = false) (owner2 : (a 2).owner = system)
    (obs : ObsCreate38 pool system a rentS m ix copy seeds c0 c1 c2 b0 b1 b2) :
    processor.create_or_allocate_pda_copy_v1 solana () (a 8) (a 2) (a 9) 8256#usize pool seeds =
      .ok (.Ok copy,()) := by
  obtain ⟨rentGet,empty,minimum,lam,cl0,cl1,cl2,builder,invoke⟩ := obs
  have eq0 := cloneRow _ _ _ cl0
  have eq1 := cloneRow _ _ _ cl1
  have eq2 := cloneRow _ _ _ cl2
  subst c0 c1 c2
  simp only [SysSlice31,SignerSeeds30] at invoke
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have cast : UScalar.cast .U64 (8256#usize) = 8256#u64 := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
    decide
  unfold processor.create_or_allocate_pda_copy_v1 processor.fresh_account_creation_amounts_v1
    processor.require_payer_owner_and_system_program_v1
  simp [rentGet,empty,minimum,lam,cl0,cl1,cl2,builder,cast,systemId,nativeId,signer8,writable8,executable8,
    owner8,key9,owner9,executable9,signer9,writable9,owner2,eqRow,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1,
    invoke]
  done

theorem prepare_genesis_system38 (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (bump : U8) (laneBytes : Array U8 32#usize)
    (rent rentS : solana_rent.Rent) (lam m : U64) (ix : solana_instruction.Instruction)
    (c0 c1 c2 : solana_account_info.AccountInfo) (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (key9 : (raw 9).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes)
    (exempt : solana_rent.Rent.is_exempt rent lam 8256#usize = .ok true)
    (obs : ObsCreate38 pool system (Accounts38 pool token loader system nativeLoader raw) rentS m ix
      (CreatedPage30 pool lam) (SeedsBump30 laneBytes 0#u64 bump) c0 c1 c2 b0 b1 b2) :
    let a := Accounts38 pool token loader system nativeLoader raw
    pair_forest.prepare_deposit_writable_page_v1 solana pool (Entry28 a) (a 1) (a 2)
      (.FreshGenesis .CreateOrAllocateSystemOwned bump) false 3#usize rent () = .ok (.Ok (2#usize,some 8256#usize,none),()) := by
  dsimp only
  have asRef := fixed.2.2.2.2.2.2.2.2.1 (raw 1).key laneBytes keyBytes
  have payer := payer38 fixed pool token loader system nativeLoader raw key9 systemId nativeId
  have create := create_or_allocate38 fixed pool system nativeLoader (Accounts38 pool token loader system nativeLoader raw)
    systemId nativeId cloneRow rentS m ix (CreatedPage30 pool lam) (SeedsBump30 laneBytes 0#u64 bump) c0 c1 c2 b0 b1 b2
    (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
    (by simp [Accounts38,Accounts28])
    (by simp [Accounts38,Accounts28,key9]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
    (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) obs
  have required := require_copy30 fixed pool (Accounts38 pool token loader system nativeLoader raw 2) lam rent
    (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) exempt
  have size := page_size3
  have len := createdPage_len30 pool lam
  unfold pair_forest.prepare_deposit_writable_page_v1 pair_forest.prepare_fresh_deposit_page_v1
  simp only [SeedsBump30] at create
  simp only [Bool.false_eq_true,ite_false,entry28_payer,entry28_system,payer,preparation_eq30,keys38,asRef,size,create,required,len,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,ite_true,if_true]
  simp [required,len,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,page_index29]

#print axioms create_or_allocate38
#print axioms prepare_genesis_system38
#print axioms payer38
end AspisRefine.BorrowFix38
end
