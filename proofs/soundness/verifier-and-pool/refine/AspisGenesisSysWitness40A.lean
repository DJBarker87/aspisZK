import AspisGenesisSysJoint40A

/-! Round 40, item 3, genesis, `allocate` + `assign` branch: the one-tuple joint witness
`genesis_system_witness40a` for `deposit_layer1_40_genesis`. See `AspisGenesisSysJoint40A` for the
helper link and the copy-out row on the tuple. The hypotheses are the adopted rows, the two
builder equations at the tuple's own arguments, the page's lamport balance (`pageLamports`,
nonzero and at least the required amount) and its consequence `lam = L` for the created page,
domain conditions on the key table, and the observations `Obs40` made at the tuple's own
arguments. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40G
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix26 AspisRefine.Payment AspisRefine.BorrowFix30
open AspisRefine.BorrowFix31 AspisRefine.BorrowFix38 AspisRefine.BorrowFix39 AspisRefine.BorrowFix40
attribute [local instance] Classical.propDecidable

theorem genesis_system_witness40a
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent rentS : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (m L lam : U64) (ixA ixG : solana_instruction.Instruction)
    (g : Fin 10 → Guard14) (r : Fin 10 → Release14)
    (back : Fin 10 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (poolNotSystem : pool ≠ system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (allocateRow : AspisContracts.SdkInstructionBuilders.poolAllocate)
    (assignRow : AspisContracts.SdkInstructionBuilders.poolAssign)
    (boundRow : AspisContracts.SdkInstructionBuilders.systemMetas33)
    (existRow : AspisContracts.SdkInstructionBuilders.systemMetasExist33)
    (distinct : Distinct28 (Accounts38 pool token loader system nativeLoader raw))
    (tokenKey : (raw 7).key = token) (systemKey : (raw 9).key = system)
    (nonzeroKeys : NonzeroKeyDomain28 token raw)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt28
      (Accounts38 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (pageLamports : lamports (Accounts38 pool token loader system nativeLoader raw 2).lamports = L)
    (nonzero : L ≠ 0#u64) (enough : (core.cmp.impls.OrdU64.max m 1#u64).val ≤ L.val)
    (lamEq : lam = L)
    (bA : solana_system_interface.instruction.allocate (raw 2).key 8256#u64 = .ok ixA)
    (bG : solana_system_interface.instruction.assign (raw 2).key pool = .ok ixG) :
    let a := Accounts38 pool token loader system nativeLoader raw
    let V := V38 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize),
    let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump
      (AspisRefine.PoolHash27.GenesisTree27 empty)
    let images := EntryImages38 token base bytes masterImage laneImage
    let cells := Cells28 a images
    let c : Ctx39 := ⟨pool,token,a,V,cells,lamports,base,rest,lam,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,
      legA40 pool a ixA ixG lam⟩
    let root := GenesisRoot39 c
    ObsConsistent40 (CreateC40a pool a rentS m ixA ixG lam (bytes 1) pageBump)
      pool token loader system nativeLoader vaultAuthority zero rent a V bytes images g r lamports back inputs
      prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump
      lam ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs40 pool token loader system nativeLoader vaultAuthority rent a V (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes
       cells lamports base g r back lam
       (ObsCreateA39 pool system a rentS m L ixA ixG (CreatedPage30 pool lam)
         (SeedsBump30 (bytes 1) 0#u64 pageBump) (a 8) (a 2) (a 9) (back 8) (back 2) (back 9)) →
     HandlerSuccess38 pool a rent runtime runtime ∧
     Antecedent40 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction28 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧ SystemBodies26 system root) := by
  have whole := genesis_whole40 pool token loader system nativeLoader vaultAuthority raw deployment
    registry authority binding masterBump laneBump pageBump vaultBump authorityBump base rest rent
    runtime lamports lam
    (fun laneBytes pageBump => ObsCreateA39 pool system (Accounts38 pool token loader system nativeLoader raw)
      rentS m L ixA ixG (CreatedPage30 pool lam) (SeedsBump30 laneBytes 0#u64 pageBump)
      (Accounts38 pool token loader system nativeLoader raw 8)
      (Accounts38 pool token loader system nativeLoader raw 2)
      (Accounts38 pool token loader system nativeLoader raw 9) (back 8) (back 2) (back 9))
    (fun laneBytes pageBump => CreateC40a pool (Accounts38 pool token loader system nativeLoader raw) rentS m
      ixA ixG lam laneBytes pageBump)
    (legA40 pool (Accounts38 pool token loader system nativeLoader raw) ixA ixG lam)
    (fun systemId pre => legfA40 system pool (Accounts38 pool token loader system nativeLoader raw) ixA ixG
      lam allocateRow assignRow boundRow existRow systemId
      (by simpa [Accounts38,Accounts28] using bA) (by simpa [Accounts38,Accounts28] using bG) pre)
    g r back fixed keyReturnTotality programsDifferent poolNotSystem systemTokenRow distinct tokenKey
    nonzeroKeys separation nonzeroBindings chunks
    (fun laneBytes pageBump => createC40a pool (Accounts38 pool token loader system nativeLoader raw) rentS m
      ixA ixG lam laneBytes pageBump)
    (fun laneBytes systemId nativeId cloneRow keyBytes exempt pageBump obs =>
      prepare_genesis_system39a fixed pool token loader system nativeLoader raw pageBump laneBytes rent rentS lam
        m L ixA ixG _ _ _ _ _ _ systemKey systemId nativeId cloneRow keyBytes exempt nonzero enough obs)
    (fun laneBytes systemId nativeId cloneRow pageBump obs =>
      create_or_allocate39a fixed pool system nativeLoader (Accounts38 pool token loader system nativeLoader raw)
        systemId nativeId cloneRow rentS m L ixA ixG (CreatedPage30 pool lam)
        (SeedsBump30 laneBytes 0#u64 pageBump) _ _ _ _ _ _
        (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
        (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28,systemKey])
        (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
        (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) nonzero enough obs)
  dsimp only at whole ⊢
  obtain ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,-,consistent,-,-,final⟩ := whole
  refine ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,consistent,?_⟩
  intro carried cloneRow obs
  obtain ⟨handler,⟨anteMain,different,pageOwned,-,-,-⟩,frames,rowS,loadOk,selectOk,asRefOk⟩ :=
    final carried cloneRow obs
  obtain ⟨obsLoad,obsSelect,obsPlan,obsSettle,obsCreate,exempt,obsWrite,lengths,emptyTable,balances,heightSdk,topSdk,
    systemId,nativeId,_notNative⟩ := obs
  obtain ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩ := obsPlan
  obtain ⟨rentGet,emptyNext,minimum,lamNext,cl0,cl1,cl2,bA',bG',invA,invG⟩ := obsCreate
  have systemToken : system ≠ token := systemTokenRow system token systemId tokenId
  refine ⟨handler,⟨anteMain,different,pageOwned,?_,?_⟩,frames,rowS⟩
  · exact helper_link_witness40a fixed system nativeLoader _ ixA ixG rentS m L rfl
      (legfA40 system pool _ ixA ixG lam allocateRow assignRow boundRow existRow systemId
        (by simpa [Accounts38,Accounts28] using bA) (by simpa [Accounts38,Accounts28] using bG) _)
      systemToken systemId nativeId nonzero enough
      (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
      (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28,systemKey])
      (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28]) (by simp [Accounts38,Accounts28])
      (by simp [Accounts38,Accounts28]) (by simp [Accounts38]) rentGet emptyNext minimum lamNext
      (by simpa [Accounts38,Accounts28] using bA) (by simpa [Accounts38,Accounts28] using bG)
  · exact last_copy_row_witness40a system _ ixA ixG rfl
      (legfA40 system pool _ ixA ixG lam allocateRow assignRow boundRow existRow systemId
        (by simpa [Accounts38,Accounts28] using bA) (by simpa [Accounts38,Accounts28] using bG) _)
      systemToken (bytes 1) pageBump inputs loadOk selectOk asRefOk invG

#print axioms genesis_system_witness40a
end AspisRefine.BorrowFix40G
end
