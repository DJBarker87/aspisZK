import AspisRolloverStatement33
import AspisRolloverWhole33
import AspisRolloverWitness31
import AspisRolloverJoint32
import contracts.SdkInstructionBuilders_systemMetasExist33

/-! Round 33, items 2 and 3.

`last_copy_row_witness33`: `LastSystemCopyRow33` on the round 30 witness trace, from the
observed `invoke_signed_copy_v1` call (the one the execution made, at its own seeds and
index 1) and the equations the witness derives for the emitted entry code
(`load_deposit_inputs_v1`, `select_deposit_page_mode_v1`, `as_ref`). No hypothesis on
the behaviour of the opaque external at any other argument tuple: the row at the
occurrence fixes the seeds and the index, so the observed result is the only result the
row speaks about.

`rollover_joint_witness33`: one tuple for every premise of `deposit_layer1_33`:
`HandlerSuccess30 ∧ Antecedent33 ∧ CpiFrames26 root ∧ SystemBodies26 system root`, together
with `ObsConsistent30`. Hypotheses beyond the adopted rows: see PREMISES.md. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix31
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
open AspisRefine.BorrowFix30 AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.PoolHash2
attribute [local instance] Classical.propDecidable

theorem last_copy_row_witness33 (system : solana_pubkey.Pubkey) (c : Ctx30) (systemToken : system ≠ c.token)
    (laneBytes : Array U8 32#usize) (pageBump : U8) (inputs : pair_forest.DepositInputsV1)
    (loadOk : pair_forest.load_deposit_inputs_v1 c.pool (Entry26 (layout26 .rollover) c.a) OneData10 =
      .ok (.Ok inputs))
    (selectOk : pair_forest.select_deposit_page_mode_v1 c.pool (Entry26 (layout26 .rollover) c.a) (c.a 1) (c.a 2)
      inputs.lane inputs.append.root_sequence false =
      .ok (.Ok (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 pageBump,4#usize,11#usize)))
    (asRefOk : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (c.a 1).key =
      .ok (Array.to_slice laneBytes))
    (obs : account_write.invoke_signed_copy_v1 c.ix (SysSlice30 c.a)
      (SignerSeeds30 (SeedsBump30 laneBytes 1#u64 pageBump)) 1#usize = .ok (.Ok (CreatedPage30 c.pool c.lam))) :
    LastSystemCopyRow33 c.pool system c.a OneData10 (RolloverRoot30 c) := by
  intro entryIx b w2 sys tok rest hroot hshape q hq inputs' next bump s load' select' asref' ix infos
  have hsys := sys_eq30 system c systemToken entryIx b w2 sys tok rest hroot hshape
  subst hsys
  have hq' : sysCall30 c = q := by simpa using hq
  subst hq'
  have e1 := core.result.Result.Ok.inj (Result.ok_injective (load'.symm.trans loadOk))
  subst e1
  have e2 := core.result.Result.Ok.inj (Result.ok_injective (select'.symm.trans selectOk))
  obtain ⟨hmode,-⟩ := Prod.mk.inj e2
  cases hmode
  have e3 := Result.ok_injective (asref'.symm.trans asRefOk)
  subst e3
  intro reached copy account hrun hidx
  obtain ⟨-,signers,bf,af,body,hq''⟩ := reached
  simp only [sysCall30,Execution21.call.injEq] at hq''
  obtain ⟨hix,hinfos,-⟩ := hq''
  subst hix hinfos
  have hseeds : PageSeeds30 (Array.to_slice laneBytes) 1#u64 pageBump = SeedsBump30 laneBytes 1#u64 pageBump := rfl
  rw [hseeds] at hrun
  rw [sysSlice30_eq] at obs
  have same := core.result.Result.Ok.inj (Result.ok_injective (hrun.symm.trans obs))
  have index : Slice.index_usize (SystemInfos26 (layout26 .rollover) c.a) 1#usize = .ok (c.a 3) := by
    first
    | rfl
    | (simp [Slice.index_usize,SystemInfos26,layout26,Slice.from]; rfl)
  have acc := Result.ok_injective (hidx.symm.trans index)
  subst acc
  rw [same]
  exact copy_row_consequent31 c

theorem rollover_joint_witness33
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump0 pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent rentS : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (m lam : U64) (ix : solana_instruction.Instruction)
    (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (poolNotSystem : pool ≠ system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (builderRow : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
    (boundRow : AspisContracts.SdkInstructionBuilders.systemMetas33)
    (existRow : AspisContracts.SdkInstructionBuilders.systemMetasExist33)
    (distinct : Distinct30 (Accounts30 pool token loader system nativeLoader raw))
    (tokenKey : (raw 8).key = token) (systemKey : (raw 10).key = system)
    (nonzeroKeys : NonzeroKeyDomain30 token (Accounts30 pool token loader system nativeLoader raw))
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt30
      (Accounts30 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (zeroLamports : lamports (Accounts30 pool token loader system nativeLoader raw 3).lamports = 0#u64)
    (builderEq : solana_system_interface.instruction.create_account (raw 9).key (raw 3).key
      (core.cmp.impls.OrdU64.max m 1#u64) 8256#u64 pool = .ok ix) :
    let a := Accounts30 pool token loader system nativeLoader raw
    let V := V30 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize),
    let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump inputs.lane.tree
    let pageImage := CurrentPage30 (bytes 1) ZeroDigest11 inputs.lane.tree.root
    let images := EntryImages30 token base bytes masterImage laneImage pageImage
    let cells := Cells30 a images
    let c : Ctx30 := ⟨pool,token,a,V,cells,lamports,base,rest,lam,core.cmp.impls.OrdU64.max m 1#u64,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,ix⟩
    let root := RolloverRoot30 c
    ObsConsistent30 pool token loader system nativeLoader vaultAuthority zero rent rentS a V bytes images g r lamports
      back inputs prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump0 vaultBump authorityBump
      pageBump m (core.cmp.impls.OrdU64.max m 1#u64) lam ix (CreatedPage30 pool lam)
      (SeedsBump30 (bytes 1) 1#u64 pageBump) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs30 pool token loader system nativeLoader vaultAuthority rent rentS a V (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump0 pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes
       cells lamports base g r back m lam ix →
     HandlerSuccess30 pool a rent runtime runtime ∧
     Antecedent33 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction30 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧ SystemBodies26 system root) := by
  have metas : SystemMetas30 ix (raw 9).key (raw 3).key :=
    ⟨(existRow.1 _ _ _ _ _ _ builderEq).1,(existRow.1 _ _ _ _ _ _ builderEq).2,boundRow.1 _ _ _ _ _ _ builderEq⟩
  have whole := rollover_whole33 pool token loader system nativeLoader vaultAuthority raw deployment
    registry authority binding masterBump laneBump pageBump0 pageBump vaultBump authorityBump base rest rent rentS
    runtime lamports m lam ix g r back fixed keyReturnTotality programsDifferent poolNotSystem systemTokenRow
    builderRow distinct tokenKey systemKey nonzeroKeys separation nonzeroBindings chunks zeroLamports metas
  dsimp only at whole ⊢
  obtain ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,-,-,consistent,-,-,final⟩ := whole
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
  · exact helper_link_witness31 fixed system nativeLoader _ systemToken systemId nativeId rentS m rfl
      (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30])
      (by simp [Accounts30,systemKey]) (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30])
      (by simp [Accounts30]) (by simp [Accounts30]) rentGet emptyNext minimum lamNext builder
  · exact last_copy_row_witness33 system _ systemToken (bytes 1) pageBump inputs loadOk selectOk asRefOk invoke

#print axioms last_copy_row_witness33
#print axioms rollover_joint_witness33
end AspisRefine.BorrowFix31
end
