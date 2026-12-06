import AspisGenesisSysPrepare38

/-! Round 39. The preparation of the genesis page when the page address already holds
lamports. `create_or_allocate_pda_copy_v1` (AspisX2 Funs.lean, helper lines 17940-18166) selects
its branch from the page's lamports `L` and `required = max (minimum_balance 8256) 1`:

* `L = 0`: `create_account` (line 17968, the round 38 case);
* `L ≠ 0` and `required - L` (saturating) `≠ 0`, that is `0 < L < required`: `transfer` of the
  deficit through `invoke` (line 17983, 17986), `allocate` through `invoke_signed` (17992, 17998)
  and `assign` through `invoke_signed_copy_v1` (18003, 18008);
* `L ≠ 0` and `required ≤ L`: `allocate` through `invoke_signed` (18024, 18029) and `assign`
  through `invoke_signed_copy_v1` (18034, 18039).

Every external is an observation at the tuple's own arguments. The domain conditions on `L`
are explicit hypotheses of the theorems (`0 < L.val`, `L.val < required.val`, resp.
`required.val ≤ L.val`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix39
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix26 AspisRefine.BorrowFix30 AspisRefine.BorrowFix31
open AspisRefine.BorrowFix29 AspisRefine.BorrowFix38
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem cast8256_39 : UScalar.cast .U64 (8256#usize) = 8256#u64 := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
  decide

theorem sat_val39 (req L : U64) : (core.num.U64.saturating_sub req L).val = req.val - L.val := by
  have hr : req.val < 2 ^ 64 := by
    have := req.hBounds
    simpa [UScalar.max,UScalarTy.U64] using this
  show (BitVec.ofNat 64 (Max.max 0 (req.val - L.val))).toNat = _
  rw [BitVec.toNat_ofNat,Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

/-- The deficit is nonzero exactly when the page holds fewer lamports than required. -/
theorem deficit_ne39 (req L : U64) (h : L.val < req.val) : core.num.U64.saturating_sub req L ≠ 0#u64 := by
  intro e
  have hv := congrArg UScalar.val e
  rw [sat_val39] at hv
  simp at hv
  omega

theorem deficit_zero39 (req L : U64) (h : req.val ≤ L.val) : core.num.U64.saturating_sub req L = 0#u64 := by
  apply UScalar.eq_of_val_eq
  rw [sat_val39]
  simp
  omega

/-- General amounts: the page holds `L` lamports. -/
theorem amounts39 (fixed : Fixed10) (system nativeLoader : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (rentS : solana_rent.Rent) (m L : U64)
    (signer8 : (a 8).is_signer = true) (writable8 : (a 8).is_writable = true)
    (executable8 : (a 8).executable = false) (owner8 : (a 8).owner = system)
    (key9 : (a 9).key = system) (owner9 : (a 9).owner = nativeLoader)
    (executable9 : (a 9).executable = true) (signer9 : (a 9).is_signer = false)
    (writable9 : (a 9).is_writable = false) (owner2 : (a 2).owner = system)
    (empty : solana_account_info.AccountInfo.data_is_empty (a 2) = .ok true)
    (minimum : solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m)
    (lam : solana_account_info.AccountInfo.impl.lamports (a 2) = .ok L) :
    processor.fresh_account_creation_amounts_v1 (a 8) (a 8).owner (a 2) (a 9) 8256#usize rentS =
      .ok (.Ok (core.cmp.impls.OrdU64.max m 1#u64,L)) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold processor.fresh_account_creation_amounts_v1 processor.require_payer_owner_and_system_program_v1
  simp [empty,minimum,lam,systemId,nativeId,signer8,writable8,executable8,owner8,key9,owner9,executable9,
    signer9,writable9,owner2,eqRow,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

/-- Observations of the System leg when the page holds `L` lamports with `0 < L < required`:
Rent, emptiness and lamports of the page, the three clones, the three builders, the unsigned
`transfer` invocation, the signed `allocate` invocation and the signed `assign` invocation
with its copy. -/
def ObsCreateT39 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rentS : solana_rent.Rent) (m L : U64) (ixT ixA ixG : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit) : Prop :=
  solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rentS) ∧
  solana_account_info.AccountInfo.data_is_empty (a 2) = .ok true ∧
  solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m ∧
  solana_account_info.AccountInfo.impl.lamports (a 2) = .ok L ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 8) = .ok (c0,b0) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 2) = .ok (c1,b1) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 9) = .ok (c2,b2) ∧
  solana_system_interface.instruction.transfer (a 8).key (a 2).key
    (core.num.U64.saturating_sub (core.cmp.impls.OrdU64.max m 1#u64) L) = .ok ixT ∧
  solana_system_interface.instruction.allocate (a 2).key 8256#u64 = .ok ixA ∧
  solana_system_interface.instruction.assign (a 2).key pool = .ok ixG ∧
  solana_program.program.invoke ixT (SysSlice31 (a 8) (a 2) (a 9)) = .ok (.Ok ()) ∧
  solana_program.program.invoke_signed ixA (SysSlice31 (a 8) (a 2) (a 9)) (SignerSeeds30 seeds) = .ok (.Ok ()) ∧
  account_write.invoke_signed_copy_v1 ixG (SysSlice31 (a 8) (a 2) (a 9)) (SignerSeeds30 seeds) 1#usize =
    .ok (.Ok copy)

/-- Observations of the System leg when the page already holds `L ≥ required` lamports: no
transfer, the signed `allocate` and the signed `assign` with its copy. -/
def ObsCreateA39 (pool system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rentS : solana_rent.Rent) (m L : U64) (ixA ixG : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit) : Prop :=
  solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rentS) ∧
  solana_account_info.AccountInfo.data_is_empty (a 2) = .ok true ∧
  solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m ∧
  solana_account_info.AccountInfo.impl.lamports (a 2) = .ok L ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 8) = .ok (c0,b0) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 2) = .ok (c1,b1) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 9) = .ok (c2,b2) ∧
  solana_system_interface.instruction.allocate (a 2).key 8256#u64 = .ok ixA ∧
  solana_system_interface.instruction.assign (a 2).key pool = .ok ixG ∧
  solana_program.program.invoke_signed ixA (SysSlice31 (a 8) (a 2) (a 9)) (SignerSeeds30 seeds) = .ok (.Ok ()) ∧
  account_write.invoke_signed_copy_v1 ixG (SysSlice31 (a 8) (a 2) (a 9)) (SignerSeeds30 seeds) 1#usize =
    .ok (.Ok copy)

theorem create_or_allocate39t
    (fixed : Fixed10) (pool system nativeLoader : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (rentS : solana_rent.Rent) (m L : U64) (ixT ixA ixG : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (signer8 : (a 8).is_signer = true) (writable8 : (a 8).is_writable = true)
    (executable8 : (a 8).executable = false) (owner8 : (a 8).owner = system)
    (key9 : (a 9).key = system) (owner9 : (a 9).owner = nativeLoader)
    (executable9 : (a 9).executable = true) (signer9 : (a 9).is_signer = false)
    (writable9 : (a 9).is_writable = false) (owner2 : (a 2).owner = system)
    (nonzero : L ≠ 0#u64) (below : L.val < (core.cmp.impls.OrdU64.max m 1#u64).val)
    (obs : ObsCreateT39 pool system a rentS m L ixT ixA ixG copy seeds c0 c1 c2 b0 b1 b2) :
    processor.create_or_allocate_pda_copy_v1 solana () (a 8) (a 2) (a 9) 8256#usize pool seeds =
      .ok (.Ok copy,()) := by
  obtain ⟨rentGet,empty,minimum,lam,cl0,cl1,cl2,bT,bA,bG,invT,invA,invG⟩ := obs
  have eq0 := cloneRow _ _ _ cl0
  have eq1 := cloneRow _ _ _ cl1
  have eq2 := cloneRow _ _ _ cl2
  subst c0 c1 c2
  simp only [SysSlice31,SignerSeeds30] at invT invA invG
  have amounts := amounts39 fixed system nativeLoader a systemId nativeId rentS m L signer8 writable8 executable8
    owner8 key9 owner9 executable9 signer9 writable9 owner2 empty minimum lam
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

theorem create_or_allocate39a
    (fixed : Fixed10) (pool system nativeLoader : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (rentS : solana_rent.Rent) (m L : U64) (ixA ixG : solana_instruction.Instruction)
    (copy : account_write.AccountCopyV1) (seeds : Slice (Slice U8))
    (c0 c1 c2 : solana_account_info.AccountInfo)
    (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (signer8 : (a 8).is_signer = true) (writable8 : (a 8).is_writable = true)
    (executable8 : (a 8).executable = false) (owner8 : (a 8).owner = system)
    (key9 : (a 9).key = system) (owner9 : (a 9).owner = nativeLoader)
    (executable9 : (a 9).executable = true) (signer9 : (a 9).is_signer = false)
    (writable9 : (a 9).is_writable = false) (owner2 : (a 2).owner = system)
    (nonzero : L ≠ 0#u64) (enough : (core.cmp.impls.OrdU64.max m 1#u64).val ≤ L.val)
    (obs : ObsCreateA39 pool system a rentS m L ixA ixG copy seeds c0 c1 c2 b0 b1 b2) :
    processor.create_or_allocate_pda_copy_v1 solana () (a 8) (a 2) (a 9) 8256#usize pool seeds =
      .ok (.Ok copy,()) := by
  obtain ⟨rentGet,empty,minimum,lam,cl0,cl1,cl2,bA,bG,invA,invG⟩ := obs
  have eq0 := cloneRow _ _ _ cl0
  have eq1 := cloneRow _ _ _ cl1
  have eq2 := cloneRow _ _ _ cl2
  subst c0 c1 c2
  simp only [SysSlice31,SignerSeeds30] at invA invG
  have amounts := amounts39 fixed system nativeLoader a systemId nativeId rentS m L signer8 writable8 executable8
    owner8 key9 owner9 executable9 signer9 writable9 owner2 empty minimum lam
  have dz := deficit_zero39 _ L enough
  have nz : (L = 0#u64) = False := eq_false nonzero
  unfold processor.create_or_allocate_pda_copy_v1
  simp [rentGet,amounts,cl0,cl1,cl2,bA,bG,cast8256_39,nz,dz,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1,
    invA,invG]
  done


theorem prepare_genesis_system39t (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (bump : U8) (laneBytes : Array U8 32#usize)
    (rent rentS : solana_rent.Rent) (lam m L : U64) (ixT ixA ixG : solana_instruction.Instruction)
    (c0 c1 c2 : solana_account_info.AccountInfo) (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (key9 : (raw 9).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes)
    (exempt : solana_rent.Rent.is_exempt rent lam 8256#usize = .ok true)
    (nonzero : L ≠ 0#u64) (below : L.val < (core.cmp.impls.OrdU64.max m 1#u64).val)
    (obs : ObsCreateT39 pool system (Accounts38 pool token loader system nativeLoader raw) rentS m L ixT ixA ixG
      (CreatedPage30 pool lam) (SeedsBump30 laneBytes 0#u64 bump) c0 c1 c2 b0 b1 b2) :
    let a := Accounts38 pool token loader system nativeLoader raw
    pair_forest.prepare_deposit_writable_page_v1 solana pool (Entry28 a) (a 1) (a 2)
      (.FreshGenesis .CreateOrAllocateSystemOwned bump) false 3#usize rent () = .ok (.Ok (2#usize,some 8256#usize,none),()) := by
  dsimp only
  have asRef := fixed.2.2.2.2.2.2.2.2.1 (raw 1).key laneBytes keyBytes
  have payer := payer38 fixed pool token loader system nativeLoader raw key9 systemId nativeId
  have create := create_or_allocate39t fixed pool system nativeLoader (Accounts38 pool token loader system nativeLoader raw)
    systemId nativeId cloneRow rentS m L ixT ixA ixG (CreatedPage30 pool lam) (SeedsBump30 laneBytes 0#u64 bump) c0 c1 c2 b0 b1 b2
    (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
    (by simp [Accounts38,Accounts28])
    (by simp [Accounts38,Accounts28,key9]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
    (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
    nonzero below obs
  have required := require_copy30 fixed pool (Accounts38 pool token loader system nativeLoader raw 2) lam rent
    (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) exempt
  have size := page_size3
  have len := createdPage_len30 pool lam
  unfold pair_forest.prepare_deposit_writable_page_v1 pair_forest.prepare_fresh_deposit_page_v1
  simp only [SeedsBump30] at create
  simp only [Bool.false_eq_true,ite_false,entry28_payer,entry28_system,payer,preparation_eq30,keys38,asRef,size,create,required,len,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,ite_true,if_true]
  simp [required,len,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,page_index29]


theorem prepare_genesis_system39a (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (bump : U8) (laneBytes : Array U8 32#usize)
    (rent rentS : solana_rent.Rent) (lam m L : U64) (ixA ixG : solana_instruction.Instruction)
    (c0 c1 c2 : solana_account_info.AccountInfo) (b0 b1 b2 : solana_account_info.AccountInfo → Unit)
    (key9 : (raw 9).key = system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes)
    (exempt : solana_rent.Rent.is_exempt rent lam 8256#usize = .ok true)
    (nonzero : L ≠ 0#u64) (enough : (core.cmp.impls.OrdU64.max m 1#u64).val ≤ L.val)
    (obs : ObsCreateA39 pool system (Accounts38 pool token loader system nativeLoader raw) rentS m L ixA ixG
      (CreatedPage30 pool lam) (SeedsBump30 laneBytes 0#u64 bump) c0 c1 c2 b0 b1 b2) :
    let a := Accounts38 pool token loader system nativeLoader raw
    pair_forest.prepare_deposit_writable_page_v1 solana pool (Entry28 a) (a 1) (a 2)
      (.FreshGenesis .CreateOrAllocateSystemOwned bump) false 3#usize rent () = .ok (.Ok (2#usize,some 8256#usize,none),()) := by
  dsimp only
  have asRef := fixed.2.2.2.2.2.2.2.2.1 (raw 1).key laneBytes keyBytes
  have payer := payer38 fixed pool token loader system nativeLoader raw key9 systemId nativeId
  have create := create_or_allocate39a fixed pool system nativeLoader (Accounts38 pool token loader system nativeLoader raw)
    systemId nativeId cloneRow rentS m L ixA ixG (CreatedPage30 pool lam) (SeedsBump30 laneBytes 0#u64 bump) c0 c1 c2 b0 b1 b2
    (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
    (by simp [Accounts38,Accounts28])
    (by simp [Accounts38,Accounts28,key9]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
    (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
    nonzero enough obs
  have required := require_copy30 fixed pool (Accounts38 pool token loader system nativeLoader raw 2) lam rent
    (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) exempt
  have size := page_size3
  have len := createdPage_len30 pool lam
  unfold pair_forest.prepare_deposit_writable_page_v1 pair_forest.prepare_fresh_deposit_page_v1
  simp only [SeedsBump30] at create
  simp only [Bool.false_eq_true,ite_false,entry28_payer,entry28_system,payer,preparation_eq30,keys38,asRef,size,create,required,len,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,ite_true,if_true]
  simp [required,len,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,page_index29]

#print axioms sat_val39
#print axioms prepare_genesis_system39t
#print axioms prepare_genesis_system39a
#print axioms deficit_ne39
#print axioms deficit_zero39
#print axioms amounts39
#print axioms create_or_allocate39t
#print axioms create_or_allocate39a
end AspisRefine.BorrowFix39
end
