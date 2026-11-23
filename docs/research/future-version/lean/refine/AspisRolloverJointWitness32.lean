import AspisRolloverJoint32

/-! Round 32, item 3: the one-tuple joint witness. See `AspisRolloverJoint32` for what
is assumed. The tuple is the round 30 witness trace (`rollover_whole_and_consistent30`):
eleven accounts, the lane at index 255, a current page with 256 filled roots, a
System-owned next page created by one `create_account` call.

The conclusion lists, on that one tuple and its one execution tree `root`, every premise
of `deposit_layer1_32` that is not an adopted row taken as a hypothesis:
`Antecedent31` (with `HelperLink31` and `LastSystemCopyRow31`), `CpiFrames26`,
candidate row S, `SystemBuilderBound32`, together with `HandlerSuccess30` and
`ObsConsistent30`. -/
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

theorem rollover_joint_witness32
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
    (builders : SystemBuilderAccounts31)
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
     OkOnlyAt32 ix (SysSlice30 a) (SignerSeeds30 (SeedsBump30 (bytes 1) 1#u64 pageBump)) 1#usize →
     HandlerSuccess30 pool a rent runtime runtime ∧
     Antecedent31 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction30 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧ SystemBodies26 system root ∧ SystemBuilderBound32) := by
  have whole := rollover_whole_and_consistent30 pool token loader system nativeLoader vaultAuthority raw deployment
    registry authority binding masterBump laneBump pageBump0 pageBump vaultBump authorityBump base rest rent rentS
    runtime lamports m lam ix g r back fixed keyReturnTotality programsDifferent poolNotSystem systemTokenRow
    builderRow distinct tokenKey systemKey nonzeroKeys separation nonzeroBindings chunks zeroLamports
    (builders.1 _ _ _ _ _ _ builderEq)
  dsimp only at whole ⊢
  obtain ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,-,-,consistent,-,-,final⟩ := whole
  refine ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,consistent,?_⟩
  intro carried cloneRow obs env
  obtain ⟨handler,⟨anteMain,different,pageOwned,-,-⟩,frames,rowS⟩ := final carried cloneRow obs
  obtain ⟨obsLoad,obsSelect,obsPlan,obsSettle,obsCreate,exempt,obsWrite,lengths,emptyTable,balances,heightSdk,topSdk,
    systemId,nativeId⟩ := obs
  obtain ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩ := obsPlan
  obtain ⟨rentGet,emptyNext,minimum,lamNext,cl0,cl1,cl2,builder,invoke⟩ := obsCreate
  have systemToken : system ≠ token := systemTokenRow system token systemId tokenId
  have ixSystem : ix.program_id = system := by
    obtain ⟨s',hs',hp⟩ := builderRow _ _ _ _ _ _ builder
    have : s' = system := Result.ok_injective (hs'.symm.trans systemId)
    subst this
    exact hp
  refine ⟨handler,⟨anteMain,different,pageOwned,?_,?_⟩,frames,rowS,bound_of_accounts32 builders⟩
  · exact helper_link_witness31 fixed system nativeLoader _ systemToken systemId nativeId rentS m rfl
      (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30])
      (by simp [Accounts30,systemKey]) (by simp [Accounts30]) (by simp [Accounts30]) (by simp [Accounts30])
      (by simp [Accounts30]) (by simp [Accounts30]) rentGet emptyNext minimum lamNext builder
  · exact last_copy_row_of_env32 system _ systemToken ixSystem _ invoke env

#print axioms rollover_joint_witness32
end AspisRefine.BorrowFix31
end
