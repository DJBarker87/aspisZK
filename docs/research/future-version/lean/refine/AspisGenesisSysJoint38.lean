import AspisGenesisSysWhole38
import AspisGenesisSysStatement38
import contracts.SdkInstructionBuilders_systemMetasExist33

/-! Round 38, item 3. `genesis_system_witness38`: one tuple for every premise of
`deposit_layer1_38`,

  `HandlerSuccess38 ∧ Antecedent38 ∧ CpiFrames26 root ∧ SystemBodies26 system root`,

together with `ObsConsistent38`. `Antecedent38` contains `HelperLink38` (identification 4(c);
proved on the tuple from the observations by `helper_link_witness38`: the helper's instruction
list is the one `create_account` the tuple's builder observation returns) and
`LastSystemCopyRow38` (the adopted copy-out row at the occurrence's own seeds and index;
proved on the tuple from the observed `invoke_signed_copy_v1` call by `last_copy_row_witness38`,
with no statement about the opaque external at any other argument tuple). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix26 AspisRefine.Payment AspisRefine.BorrowFix30
open AspisRefine.BorrowFix31
attribute [local instance] Classical.propDecidable

theorem cast8256_38 : UScalar.cast .U64 (8256#usize) = 8256#u64 := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
  decide

theorem amounts38 (fixed : Fixed10) (system nativeLoader : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (rentS : solana_rent.Rent) (m : U64)
    (signer8 : (a 8).is_signer = true) (writable8 : (a 8).is_writable = true)
    (executable8 : (a 8).executable = false) (owner8 : (a 8).owner = system)
    (key9 : (a 9).key = system) (owner9 : (a 9).owner = nativeLoader)
    (executable9 : (a 9).executable = true) (signer9 : (a 9).is_signer = false)
    (writable9 : (a 9).is_writable = false) (owner2 : (a 2).owner = system)
    (empty : solana_account_info.AccountInfo.data_is_empty (a 2) = .ok true)
    (minimum : solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m)
    (lam : solana_account_info.AccountInfo.impl.lamports (a 2) = .ok 0#u64) :
    processor.fresh_account_creation_amounts_v1 (a 8) (a 8).owner (a 2) (a 9) 8256#usize rentS =
      .ok (.Ok (core.cmp.impls.OrdU64.max m 1#u64,0#u64)) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold processor.fresh_account_creation_amounts_v1 processor.require_payer_owner_and_system_program_v1
  simp [empty,minimum,lam,systemId,nativeId,signer8,writable8,executable8,owner8,key9,owner9,executable9,
    signer9,writable9,owner2,eqRow,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

/-- `HelperLink38` holds of the witness trace: the helper's instruction list is `[c.ix]`. -/
theorem helper_link_witness38 (fixed : Fixed10) (system nativeLoader : solana_pubkey.Pubkey) (c : Ctx38)
    (systemToken : system ≠ c.token)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (rentS : solana_rent.Rent) (m : U64) (hreq : c.required = core.cmp.impls.OrdU64.max m 1#u64)
    (signer8 : (c.a 8).is_signer = true) (writable8 : (c.a 8).is_writable = true)
    (executable8 : (c.a 8).executable = false) (owner8 : (c.a 8).owner = system)
    (key9 : (c.a 9).key = system) (owner9 : (c.a 9).owner = nativeLoader)
    (executable9 : (c.a 9).executable = true) (signer9 : (c.a 9).is_signer = false)
    (writable9 : (c.a 9).is_writable = false) (owner2 : (c.a 2).owner = system)
    (rentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rentS))
    (empty : solana_account_info.AccountInfo.data_is_empty (c.a 2) = .ok true)
    (minimum : solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m)
    (lam : solana_account_info.AccountInfo.impl.lamports (c.a 2) = .ok 0#u64)
    (builder : solana_system_interface.instruction.create_account (c.a 8).key (c.a 2).key c.required 8256#u64
      c.pool = .ok c.ix) :
    HelperLink38 c.pool system c.a (GenesisSysRoot38 c) := by
  intro entryIx b w2 sys tok rest hroot hshape is hinstrs
  have sysEq := sys_eq38 system c systemToken entryIx b w2 sys tok rest hroot hshape
  subst sysEq
  obtain ⟨rentVal,req,accl,hget,hamt,cases⟩ := hinstrs
  have rentEq : rentVal = rentS :=
    core.result.Result.Ok.inj (Result.ok_injective (hget.symm.trans rentGet))
  subst rentEq
  have amounts := amounts38 fixed system nativeLoader c.a systemId nativeId rentVal m signer8 writable8 executable8
    owner8 key9 owner9 executable9 signer9 writable9 owner2 empty minimum lam
  have pair := core.result.Result.Ok.inj (Result.ok_injective (hamt.symm.trans amounts))
  obtain ⟨hreq',haccl⟩ := Prod.mk.inj pair
  subst hreq' haccl
  rcases cases with ⟨-,i,hb,rfl⟩ | ⟨hne,-⟩ | ⟨hne,-⟩
  · rw [cast8256_38,← hreq] at hb
    have : i = c.ix := Result.ok_injective (hb.symm.trans builder)
    subst this
    rfl
  · exact absurd rfl hne
  · exact absurd rfl hne

/-- The consequent of the copy-row instance at the observed occurrence: the copy the helper
returned is the post-state at the new page of the System call. -/
theorem copy_row_consequent38 (c : Ctx38) : (sysCall38 c).post (c.a 2).key = CreatedPage30 c.pool c.lam := by
  change b'38 c (c.a 2).key = CreatedPage30 c.pool c.lam
  simp [b'38]

theorem last_copy_row_witness38 (system : solana_pubkey.Pubkey) (c : Ctx38) (systemToken : system ≠ c.token)
    (laneBytes : Array U8 32#usize) (pageBump : U8) (inputs : pair_forest.DepositInputsV1)
    (loadOk : pair_forest.load_deposit_inputs_v1 c.pool (Entry26 (layout26 .genesis) c.a) OneData10 =
      .ok (.Ok inputs))
    (selectOk : pair_forest.select_deposit_page_mode_v1 c.pool (Entry26 (layout26 .genesis) c.a) (c.a 1) (c.a 2)
      inputs.lane inputs.append.root_sequence false =
      .ok (.Ok (.FreshGenesis .CreateOrAllocateSystemOwned pageBump,3#usize,10#usize)))
    (asRefOk : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (c.a 1).key =
      .ok (Array.to_slice laneBytes))
    (obs : account_write.invoke_signed_copy_v1 c.ix (SysSlice31 (c.a 8) (c.a 2) (c.a 9))
      (SignerSeeds30 (SeedsBump30 laneBytes 0#u64 pageBump)) 1#usize = .ok (.Ok (CreatedPage30 c.pool c.lam))) :
    LastSystemCopyRow38 c.pool system c.a OneData10 (GenesisSysRoot38 c) := by
  intro entryIx b w2 sys tok rest hroot hshape q hq inputs' bump s load' select' asref' ix infos
  have hsys := sys_eq38 system c systemToken entryIx b w2 sys tok rest hroot hshape
  subst hsys
  have hq' : sysCall38 c = q := by simpa using hq
  subst hq'
  have e1 := core.result.Result.Ok.inj (Result.ok_injective (load'.symm.trans loadOk))
  subst e1
  have e2 := core.result.Result.Ok.inj (Result.ok_injective (select'.symm.trans selectOk))
  obtain ⟨hmode,-⟩ := Prod.mk.inj e2
  have hbump := (pair_forest.PairForestDepositPageModeV1.FreshGenesis.inj hmode).2
  subst hbump
  have e3 := Result.ok_injective (asref'.symm.trans asRefOk)
  subst e3
  intro reached copy account hrun hidx
  obtain ⟨-,signers,bf,af,body,hq''⟩ := reached
  simp only [sysCall38,Execution21.call.injEq] at hq''
  obtain ⟨hix,hinfos,-⟩ := hq''
  subst hix hinfos
  have hseeds : PageSeeds30 (Array.to_slice laneBytes) 0#u64 bump = SeedsBump30 laneBytes 0#u64 bump := rfl
  rw [hseeds] at hrun
  rw [sysSlice38_eq] at obs
  have same := core.result.Result.Ok.inj (Result.ok_injective (hrun.symm.trans obs))
  have index : Slice.index_usize (SystemInfos26 (layout26 .genesis) c.a) 1#usize = .ok (c.a 2) := by
    first
    | rfl
    | (simp [Slice.index_usize,SystemInfos26,layout26,Slice.from]; rfl)
  have acc := Result.ok_injective (hidx.symm.trans index)
  subst acc
  rw [same]
  exact copy_row_consequent38 c

theorem genesis_system_witness38
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent rentS : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (m lam : U64) (ix : solana_instruction.Instruction)
    (g : Fin 10 → Guard14) (r : Fin 10 → Release14)
    (back : Fin 10 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (poolNotSystem : pool ≠ system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (builderRow : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
    (boundRow : AspisContracts.SdkInstructionBuilders.systemMetas33)
    (existRow : AspisContracts.SdkInstructionBuilders.systemMetasExist33)
    (distinct : Distinct28 (Accounts38 pool token loader system nativeLoader raw))
    (tokenKey : (raw 7).key = token) (systemKey : (raw 9).key = system)
    (nonzeroKeys : NonzeroKeyDomain28 token raw)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt28
      (Accounts38 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (zeroLamports : lamports (Accounts38 pool token loader system nativeLoader raw 2).lamports = 0#u64)
    (builderEq : solana_system_interface.instruction.create_account (raw 8).key (raw 2).key
      (core.cmp.impls.OrdU64.max m 1#u64) 8256#u64 pool = .ok ix) :
    let a := Accounts38 pool token loader system nativeLoader raw
    let V := V38 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize),
    let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump
      (AspisRefine.PoolHash27.GenesisTree27 empty)
    let images := EntryImages38 token base bytes masterImage laneImage
    let cells := Cells28 a images
    let c : Ctx38 := ⟨pool,token,a,V,cells,lamports,base,rest,lam,core.cmp.impls.OrdU64.max m 1#u64,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,ix⟩
    let root := GenesisSysRoot38 c
    ObsConsistent38 pool token loader system nativeLoader vaultAuthority zero rent rentS a V bytes images g r lamports
      back inputs prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump
      m (core.cmp.impls.OrdU64.max m 1#u64) lam ix (CreatedPage30 pool lam)
      (SeedsBump30 (bytes 1) 0#u64 pageBump) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs38 pool token loader system nativeLoader vaultAuthority rent rentS a V (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes
       cells lamports base g r back m lam ix →
     HandlerSuccess38 pool a rent runtime runtime ∧
     Antecedent38 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction28 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧ SystemBodies26 system root) := by
  have metas : SystemMetas30 ix (raw 8).key (raw 2).key :=
    ⟨(existRow.1 _ _ _ _ _ _ builderEq).1,(existRow.1 _ _ _ _ _ _ builderEq).2,boundRow.1 _ _ _ _ _ _ builderEq⟩
  have whole := genesis_sys_whole38 pool token loader system nativeLoader vaultAuthority raw deployment
    registry authority binding masterBump laneBump pageBump vaultBump authorityBump base rest rent rentS
    runtime lamports m lam ix g r back fixed keyReturnTotality programsDifferent poolNotSystem systemTokenRow
    builderRow distinct tokenKey systemKey nonzeroKeys separation nonzeroBindings chunks zeroLamports metas
  dsimp only at whole ⊢
  obtain ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,-,consistent,-,-,final⟩ := whole
  refine ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,consistent,?_⟩
  intro carried cloneRow obs
  obtain ⟨handler,⟨anteMain,different,pageOwned,-,-⟩,frames,rowS,loadOk,selectOk,asRefOk⟩ :=
    final carried cloneRow obs
  obtain ⟨obsLoad,obsSelect,obsPlan,obsSettle,obsCreate,exempt,obsWrite,lengths,emptyTable,balances,heightSdk,topSdk,
    systemId,nativeId,_notNative⟩ := obs
  obtain ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩ := obsPlan
  obtain ⟨rentGet,emptyNext,minimum,lamNext,cl0,cl1,cl2,builder,invoke⟩ := obsCreate
  have systemToken : system ≠ token := systemTokenRow system token systemId tokenId
  refine ⟨handler,⟨anteMain,different,pageOwned,?_,?_⟩,frames,rowS⟩
  · exact helper_link_witness38 fixed system nativeLoader _ systemToken systemId nativeId rentS m rfl
      (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
      (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28,systemKey])
      (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
      (by simp [Accounts38,Accounts28]) (by simp [Accounts38]) rentGet emptyNext minimum lamNext builder
  · exact last_copy_row_witness38 system _ systemToken (bytes 1) pageBump inputs loadOk selectOk asRefOk invoke

#print axioms helper_link_witness38
#print axioms last_copy_row_witness38
#print axioms genesis_system_witness38
end AspisRefine.BorrowFix38
end
