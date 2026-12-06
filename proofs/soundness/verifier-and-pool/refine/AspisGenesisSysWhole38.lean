import AspisGenesisSysWitness38

/-! Round 38. The whole-tuple theorem for the genesis deposit with a System-created page, on
one ten-account tuple: under the stated hypotheses and the observation list `Obs38` (made at
the tuple's own arguments), the emitted handler succeeds, `AntecedentB38` holds (so
`Antecedent26 .genesis`, `PageSystemOwned38`, `ReadBack38`, `SysMetas38`), `CpiFrames26` and
`SystemBodies26` hold on the same root, and the finite consistency check `ObsConsistent38`
holds. The three equations of the emitted entry code (`load_deposit_inputs_v1`,
`select_deposit_page_mode_v1`, `as_ref`) at the tuple's own values are exported for the copy-row
instance. The proof is the round 28 proof of the program-owned genesis page with the
round 30 System leg (the same emitted helper as on the rollover path, at the genesis
indices). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem genesis_sys_whole38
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
    (distinct : Distinct28 (Accounts38 pool token loader system nativeLoader raw))
    (tokenKey : (raw 7).key = token) (systemKey : (raw 9).key = system)
    (nonzeroKeys : NonzeroKeyDomain28 token raw)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt28
      (Accounts38 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (zeroLamports : lamports (Accounts38 pool token loader system nativeLoader raw 2).lamports = 0#u64)
    (metas : SystemMetas30 ix (raw 8).key (raw 2).key) :
    let a := Accounts38 pool token loader system nativeLoader raw
    let V := V38 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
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
    (∀ i : Fin 10, cells (a i.val).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero V i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs38 pool token loader system nativeLoader vaultAuthority rent rentS a V (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes
       cells lamports base g r back m lam ix →
     HandlerSuccess38 pool a rent runtime runtime ∧
     AntecedentB38 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction28 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧ SystemBodies26 system root ∧
     pair_forest.load_deposit_inputs_v1 pool (Entry26 (layout26 .genesis) a) OneData10 = .ok (.Ok inputs) ∧
     pair_forest.select_deposit_page_mode_v1 pool (Entry26 (layout26 .genesis) a) (a 1) (a 2)
       inputs.lane inputs.append.root_sequence false =
       .ok (.Ok (.FreshGenesis .CreateOrAllocateSystemOwned pageBump,3#usize,10#usize)) ∧
     solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key = .ok (Array.to_slice (bytes 1))) := by
  dsimp only
  let a := Accounts38 pool token loader system nativeLoader raw
  let V := V38 pool token loader raw
  have uniqueA : Function.Injective (fun i : Fin 10 => (a i.val).key) := by
    intro i j h; apply Fin.ext; exact distinct i.val j.val i.isLt j.isLt h
  have handlesA : Function.Injective (fun i : Fin 10 => (a i.val).data) :=
    data_handles_distinct28 a g separation uniqueA
  have refGuardsDistinct : Function.Injective g := ref_guards_distinct28 a g separation uniqueA
  obtain ⟨zero,bytes,zeroCtor,zeroBytes,returned,checked⟩ :=
    obs_consistent38 pool token loader system nativeLoader vaultAuthority V a fixed keyReturnTotality
  have nzkey := nonzeroKeys zero zeroCtor
  have nz : ∀ i : Fin 7, KeyRoles14 token vaultAuthority zero V i ≠ zero →
      (bytes i).val ≠ List.replicate 32 (0#u8) := by
    intro i different equal
    have arrayEqual : bytes i = Array.repeat 32#usize (0#u8) := by
      apply Aeneas.Std.Array.ext
      simpa [Array.repeat] using equal
    have ctor := fixed.2.1.1 _ _ (returned i)
    rw [arrayEqual] at ctor
    exact different (Result.ok_injective (ctor.symm.trans zeroCtor))
  have nzM := nz 0 (by simpa [KeyRoles14,V,V38,Accounts13,Raw8] using nzkey.1)
  have nzT := nz 2 (by simpa [KeyRoles14] using nzkey.2.2)
  have nzMint := nz 3 (by simpa [KeyRoles14,V,V38,Accounts13,Raw8] using nzkey.2.1)
  have nonzero : ∀ b ∈ [bytes 0,bytes 3,bytes 2,deployment,registry,authority,binding],
      b.val ≠ List.replicate 32 (0#u8) := by
    intro b member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | h | h | h | h
    · exact nzM
    · exact nzMint
    · exact nzT
    all_goals subst b; exact nonzeroBindings _ (by simp)
  obtain ⟨empty,masterImage,inputs,emptyOk,amount,laneEq,laneRange,indexZero,leafIndex,sequence,canonicalAppend,
      poolBinding,rootCanonical,masterValue,laneCounter,load⟩ :=
    load_relative38 pool token loader system nativeLoader raw (bytes 0) (bytes 3) (bytes 2)
      deployment registry authority binding masterBump laneBump fixed nonzero
      AspisRefine.PoolHash3.master_codec3 AspisRefine.PoolHash2.note_commitment_success
      AspisRefine.PoolHash2.deposit_lane_success AspisRefine.PoolHash2.single_output_success chunks
  let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump
    (AspisRefine.PoolHash27.GenesisTree27 empty)
  let images := EntryImages38 token base bytes masterImage laneImage
  let cells := Cells28 a images
  have keyBytes1 : solana_pubkey.Pubkey.to_bytes (a 1).key = .ok (bytes 1) := returned 1
  obtain ⟨prefixBytes,prefixOk,prefixVal⟩ := AspisRefine.PoolHash27.prefix_two27 (a 1).key (bytes 1) keyBytes1
    inputs.lane.tree.root inputs.append.root
  refine ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,masterValue,
    checked rent rentS images g r lamports back inputs prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump
      m (core.cmp.impls.OrdU64.max m 1#u64) lam ix (CreatedPage30 pool lam) (SeedsBump30 (bytes 1) 0#u64 pageBump)
      uniqueA refGuardsDistinct handlesA,
    cells_at28 a images handlesA,returned,?_⟩
  intro carried cloneRow obs
  obtain ⟨obsLoad,obsSelect,obsPlan,obsSettle,obsCreate,exempt,obsWrite,lengths,emptyTable,balances,heightSdk,topSdk,
    systemId,nativeId,notNative⟩ := obs
  have loadOk := load (g 0) (g 1) (r 0) (r 1) obsLoad
  have owner1 : (a 1).owner = pool := by simp [a,Accounts38,Accounts28]
  have owner2 : (a 2).owner = system := by simp [a,Accounts38]
  have owner6 : (a 6).owner = token := by simp [a,Accounts38,Accounts28]
  have selectOk := select_genesis_system38 pool system a inputs.lane inputs.append.root_sequence (bytes 1) pageBump
    fixed indexZero poolNotSystem owner2 (by simp [a,Accounts38,Accounts28]) (by simp [a,Accounts38,Accounts28])
    (by simp [a,Accounts38,Accounts28]) obsSelect
  have masterBytes : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok (bytes 0) := by
    have h := obsLoad.2.2.1
    rw [poolBinding] at h
    exact h
  have mintBinding : inputs.master.identity.asset_mint = bytes 3 := by rw [masterValue]; rfl
  have tokenBinding : inputs.master.identity.token_program = bytes 2 := by rw [masterValue]; rfl
  obtain ⟨v0,v1,v3,v4,v5,v6,v7⟩ := view38_at pool token loader system nativeLoader raw
  have v4' : V 4 = a 4 := v4
  have v6' : V 6 = a 6 := v6
  have window : Window38 a V := ⟨v3,v4,v5,v6,v7⟩
  obtain ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩ := obsPlan
  have planObs : ObsPlan14 pool token loader vaultAuthority V (bytes 0) (bytes 3) (bytes 2) (bytes 4) (bytes 5)
      vaultBump authorityBump base (fun i => g (TokenIndex28 i)) (fun i => r (TokenIndex28 i)) :=
    ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩
  have planOk := plan_relative38 pool token loader system nativeLoader vaultAuthority raw (bytes 0) (bytes 3)
    (bytes 2) (bytes 4) (bytes 5) vaultBump authorityBump base (fun i => g (TokenIndex28 i))
    (fun i => r (TokenIndex28 i)) inputs rent fixed distinct tokenKey amount mintBinding tokenBinding masterBytes planObs
  have settleOk := settle_relative38 pool token loader system nativeLoader vaultAuthority raw distinct tokenKey fixed
    cells lamports base runtime (bytes 3) (bytes 4) (bytes 5)
    (by simpa [V,V38,Accounts13,Raw8] using mctor) (by simpa [V,V38,Accounts13,Raw8] using sctor)
    vctor tokenId (fun i : Fin 8 => back (Fin.castLE (by omega) i)) obsSettle
  have prepareOk := prepare_genesis_system38 fixed pool token loader system nativeLoader raw pageBump (bytes 1) rent
    rentS lam m ix (a 8) (a 2) (a 9) (back 8) (back 2) (back 9) systemKey systemId nativeId cloneRow keyBytes1
    exempt obsCreate
  have createOk := create_or_allocate38 fixed pool system nativeLoader a systemId nativeId cloneRow rentS m ix
    (CreatedPage30 pool lam) (SeedsBump30 (bytes 1) 0#u64 pageBump) (a 8) (a 2) (a 9) (back 8) (back 2) (back 9)
    (by simp [a,Accounts38,Accounts28]) (by simp [a,Accounts38,Accounts28]) (by simp [a,Accounts38,Accounts28])
    (by simp [a,Accounts38,Accounts28]) (by simp [a,Accounts38,Accounts28,systemKey])
    (by simp [a,Accounts38,Accounts28]) (by simp [a,Accounts38,Accounts28]) (by simp [a,Accounts38,Accounts28])
    (by simp [a,Accounts38,Accounts28]) owner2 obsCreate
  obtain ⟨wLaneBorrow,wLaneRead,wLane,wPage⟩ := obsWrite
  have writeOk := write_genesis_system38 a inputs pageBump prefixBytes (g 1) (r 1) laneImage
    wLaneBorrow wLaneRead prefixOk wLane wPage
  have handlerOk := handler_genesis_system38 solana pool a OneData10 rent runtime runtime runtime inputs pageBump
    (Plan14 token V) 8256#usize loadOk notNative selectOk planOk prepareOk settleOk writeOk
  have ours : SourceSites26 pool .genesis a OneData10 inputs .CreateOrAllocateSystemOwned pageBump
      (Plan14 token V) (Array.to_slice prefixBytes) :=
    ⟨loadOk,selectOk,⟨rent,planOk⟩,prefixBytes,prefixOk,rfl⟩
  have sBorrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok (g 4),r 4) := by
    rw [← v4']; simpa [TokenIndex28] using bs
  have sRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 4) =
      .ok (AspisRefine.BorrowFix10.TokenImage10 base token (Head14 (bytes 3) (bytes 4)) 1#u8).copied_data.deref := by
    simpa [TokenIndex28] using rs
  have vBorrow : solana_account_info.AccountInfo.try_borrow_data (a 6) = .ok (.Ok (g 6),r 6) := by
    rw [← v6']; simpa [TokenIndex28] using bv
  have vRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 6) =
      .ok (AspisRefine.BorrowFix10.TokenImage10 base token (Head14 (bytes 3) (bytes 5)) 0#u8).copied_data.deref := by
    simpa [TokenIndex28] using rv
  have hs : Settle26 (layout26 .genesis) a = SettlementSlice10 V := settle38_eq pool token loader system nativeLoader raw
  have copySdk : account_write.invoke_copy_two_v1 (Plan14 token V).instruction
      (Settle26 (layout26 .genesis) a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)),
         VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5)))) := by
    rw [hs]; exact obsSettle.2.2.2.2.2
  obtain ⟨rentGet,emptyNext,minimum,lamNext,cl0,cl1,cl2,builder,invoke⟩ := obsCreate
  have nextEmpty : (cells (a 2).data).val = [] := by
    have h : cells (a 2).data = images 2 := cells_at28 a images handlesA 2
    rw [h]
    simp [images,EntryImages38]
  have ante := genesis_sys_antecedent38 system
    ⟨pool,token,a,V,cells,lamports,base,rest,lam,core.cmp.impls.OrdU64.max m 1#u64,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,ix⟩
    distinct window rest rfl fixed programsDifferent systemTokenRow systemId builderRow owner1 owner2 owner6
    carried cloneRow metas (g 4) (g 6) (g 1) (r 4) (r 6) (r 1) sBorrow sRead vBorrow vRead laneImage
    obsLoad.2.2.2.2.1 obsLoad.2.2.2.2.2.1 laneCounter nextEmpty lengths emptyTable balances tokenId heightSdk topSdk
    inputs pageBump ours rfl builder copySdk rent runtime runtime handlerOk
  have asRefOk : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key =
      .ok (Array.to_slice (bytes 1)) := (five_premises_from_fixed14 fixed).2.2.2.2 (a 1).key (bytes 1) keyBytes1
  have extras := extras38 system
    ⟨pool,token,a,V,cells,lamports,base,rest,lam,core.cmp.impls.OrdU64.max m 1#u64,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,ix⟩
    distinct (systemTokenRow system token systemId tokenId) owner2 metas OneData10 inputs pageBump
    (Array.to_slice (bytes 1)) loadOk selectOk asRefOk createOk
  obtain ⟨anteMain,anteFrames,anteBodies⟩ := ante
  exact ⟨handlerOk,⟨anteMain,poolNotSystem,extras.1,extras.2.1,extras.2.2⟩,anteFrames,anteBodies,loadOk,selectOk,
    asRefOk⟩

#print axioms genesis_sys_whole38
end AspisRefine.BorrowFix38
end
