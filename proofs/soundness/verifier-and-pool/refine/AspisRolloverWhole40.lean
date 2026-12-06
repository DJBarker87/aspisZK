import AspisRolloverWitness40

/-! Round 40. The whole-tuple theorem for the rollover deposit with a System-created next page,
for any System-leg branch, on one eleven-account tuple: under the stated hypotheses and the
observation list `Obs40R` (made at the tuple's own arguments), the emitted handler succeeds,
`AntecedentB40` holds (so `Antecedent26 .rollover`, `PageSystemOwned30`, `ReadBack40`,
`SysMetas40`, `token ≠ system`), `CpiFrames26` and `SystemBodies26` hold on the same root
`RolloverRoot40 c`, and the finite consistency check `ObsConsistent40R` holds. It is
`rollover_whole33` with the single `create_account` leg replaced by a leg `leg` given with its
`LegFacts40R`, and the observations of the System leg (`ObsC`), their consistency check
(`CreateC`), the preparation and the helper run derived from them (`prepareOf`, `createOf`) as
parameters; each branch supplies them from its own observations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40R
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
open AspisRefine.BorrowFix31 AspisRefine.BorrowFix39 AspisRefine.BorrowFix40
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem rollover_whole40r
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump0 pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (lam : U64)
    (ObsC CreateC : Array U8 32#usize → U8 → Prop) (leg : PhysicalAccountState → SysLeg39)
    (legf : solana_sdk_ids.system_program.id = .ok system →
      ∀ pre, LegFacts40R system pool (Accounts30 pool token loader system nativeLoader raw) lam pre (leg pre))
    (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (poolNotSystem : pool ≠ system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (distinct : Distinct30 (Accounts30 pool token loader system nativeLoader raw))
    (tokenKey : (raw 8).key = token)
    (nonzeroKeys : NonzeroKeyDomain30 token (Accounts30 pool token loader system nativeLoader raw))
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt30
      (Accounts30 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (createC : ∀ laneBytes pageBump, CreateC laneBytes pageBump)
    (prepareOf : ∀ (laneBytes : Array U8 32#usize),
      solana_sdk_ids.system_program.id = .ok system → solana_sdk_ids.native_loader.id = .ok nativeLoader →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes →
      solana_rent.Rent.is_exempt rent lam 8256#usize = .ok true →
      ∀ pageBump, ObsC laneBytes pageBump →
      pair_forest.prepare_deposit_writable_page_v1 solana pool (Entry30 (Accounts30 pool token loader system nativeLoader raw))
        ((Accounts30 pool token loader system nativeLoader raw) 1) ((Accounts30 pool token loader system nativeLoader raw) 2)
        (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 pageBump) false 4#usize rent () =
          .ok (.Ok (3#usize,some 8256#usize,none),()))
    (createOf : ∀ (laneBytes : Array U8 32#usize),
      solana_sdk_ids.system_program.id = .ok system → solana_sdk_ids.native_loader.id = .ok nativeLoader →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone → ∀ pageBump, ObsC laneBytes pageBump →
      processor.create_or_allocate_pda_copy_v1 solana () ((Accounts30 pool token loader system nativeLoader raw) 9)
        ((Accounts30 pool token loader system nativeLoader raw) 3) ((Accounts30 pool token loader system nativeLoader raw) 10)
        8256#usize pool (SeedsBump30 laneBytes 1#u64 pageBump) = .ok (.Ok (CreatedPage30 pool lam),())) :
    let a := Accounts30 pool token loader system nativeLoader raw
    let V := V30 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    inputs.lane.tree.next_leaf_index = 255#u64 ∧
    let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump inputs.lane.tree
    let pageImage := CurrentPage30 (bytes 1) ZeroDigest11 inputs.lane.tree.root
    let images := EntryImages30 token base bytes masterImage laneImage pageImage
    let cells := Cells30 a images
    let c : Ctx40R := ⟨pool,token,a,V,cells,lamports,base,rest,lam,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,leg⟩
    let root := RolloverRoot40 c
    ObsConsistent40R (CreateC (bytes 1) pageBump) pool token loader system nativeLoader vaultAuthority zero rent a V
      bytes images g r lamports back inputs prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump0 vaultBump authorityBump
      pageBump lam ∧
    (∀ i : Fin 11, cells (a i.val).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero V i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs40R pool token loader system nativeLoader vaultAuthority rent a V (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump0 pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes
       cells lamports base g r back lam (ObsC (bytes 1) pageBump) →
     HandlerSuccess30 pool a rent runtime runtime ∧
     AntecedentB40 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction30 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧ SystemBodies26 system root ∧
     pair_forest.load_deposit_inputs_v1 pool (Entry26 (layout26 .rollover) a) OneData10 = .ok (.Ok inputs) ∧
     pair_forest.select_deposit_page_mode_v1 pool (Entry26 (layout26 .rollover) a) (a 1) (a 2)
       inputs.lane inputs.append.root_sequence false =
       .ok (.Ok (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 pageBump,4#usize,11#usize)) ∧
     solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key = .ok (Array.to_slice (bytes 1))) := by
  dsimp only
  let a := Accounts30 pool token loader system nativeLoader raw
  let V := V30 pool token loader raw
  have uniqueA : Function.Injective (fun i : Fin 11 => (a i.val).key) := by
    intro i j h; apply Fin.ext; exact distinct i.val j.val i.isLt j.isLt h
  have handlesA : Function.Injective (fun i : Fin 11 => (a i.val).data) :=
    data_handles_distinct30 a g separation uniqueA
  have refGuardsDistinct : Function.Injective g := ref_guards_distinct30 a g separation uniqueA
  obtain ⟨zero,bytes,zeroCtor,zeroBytes,returned,checked⟩ :=
    obs_common40r pool token loader system nativeLoader vaultAuthority V a fixed keyReturnTotality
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
  have nzM := nz 0 (by simpa [KeyRoles14,a,V,V30,Accounts13,Raw8R,Map8_30,Accounts30] using nzkey.1)
  have nzT := nz 2 (by simpa [KeyRoles14] using nzkey.2.2)
  have nzMint := nz 3 (by simpa [KeyRoles14,a,V,V30,Accounts13,Raw8R,Map8_30,Accounts30] using nzkey.2.1)
  have nonzero : ∀ b ∈ [bytes 0,bytes 3,bytes 2,deployment,registry,authority,binding],
      b.val ≠ List.replicate 32 (0#u8) := by
    intro b member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | h | h | h | h
    · exact nzM
    · exact nzMint
    · exact nzT
    all_goals subst b; exact nonzeroBindings _ (by simp)
  obtain ⟨empty,tree,masterImage,inputs,emptyOk,amount,laneEq,laneRange,indexEq,leafIndex,sequence,canonicalAppend,
      poolBinding,rootCanonical,masterValue,laneCounter,load⟩ :=
    load_relative30 pool token loader system nativeLoader raw (bytes 0) (bytes 3) (bytes 2)
      deployment registry authority binding masterBump laneBump fixed nonzero
      AspisRefine.PoolHash3.master_codec3 AspisRefine.PoolHash2.note_commitment_success
      AspisRefine.PoolHash2.deposit_lane_success AspisRefine.PoolHash2.single_output_success chunks
  have sequenceEq : inputs.append.root_sequence = 256#u64 := by
    apply UScalar.eq_of_val_eq; simpa using sequence
  let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump inputs.lane.tree
  let pageImage := CurrentPage30 (bytes 1) ZeroDigest11 inputs.lane.tree.root
  let images := EntryImages30 token base bytes masterImage laneImage pageImage
  let cells := Cells30 a images
  have keyBytes1 : solana_pubkey.Pubkey.to_bytes (a 1).key = .ok (bytes 1) := returned 1
  obtain ⟨prefixBytes,prefixOk,_⟩ := AspisRefine.PoolHash30.prefix_one30 (a 1).key (bytes 1) keyBytes1 1#u64 256#u64
    inputs.append.root
  refine ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,masterValue,indexEq,
    ⟨checked rent images g r lamports back inputs prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump0 vaultBump authorityBump
      pageBump lam uniqueA refGuardsDistinct handlesA,createC (bytes 1) pageBump⟩,
    cells_at30 a images handlesA,returned,?_⟩
  intro carried cloneRow obs
  obtain ⟨obsLoad,obsSelect,obsPlan,obsSettle,obsCreate,exempt,obsWrite,lengths,emptyTable,balances,heightSdk,topSdk,
    systemId,nativeId,notNative⟩ := obs
  have loadOk := load (g 0) (g 1) (r 0) (r 1) obsLoad
  have owner1 : (a 1).owner = pool := by simp [a,Accounts30]
  have owner2 : (a 2).owner = pool := by simp [a,Accounts30]
  have owner3 : (a 3).owner = system := by simp [a,Accounts30]
  have owner7 : (a 7).owner = token := by simp [a,Accounts30]
  have selectOk := select_rollover30 fixed pool system a inputs.lane inputs.append.root_sequence (bytes 1)
    ZeroDigest11 pageBump0 pageBump zero_canonical11 rootCanonical indexEq sequenceEq
    poolNotSystem owner2 (by simp [a,Accounts30]) (by simp [a,Accounts30]) (by simp [a,Accounts30])
    owner3 (by simp [a,Accounts30]) (by simp [a,Accounts30]) (by simp [a,Accounts30]) (g 2) (r 2) obsSelect
  have masterBytes : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok (bytes 0) := by
    have h := obsLoad.2.2.1
    rw [poolBinding] at h
    exact h
  have mintBinding : inputs.master.identity.asset_mint = bytes 3 := by rw [masterValue]; rfl
  have tokenBinding : inputs.master.identity.token_program = bytes 2 := by rw [masterValue]; rfl
  obtain ⟨v0,v1,v3,v4,v5,v6,v7⟩ := view30_at pool token loader system nativeLoader raw
  have v4' : V 4 = a 5 := v4
  have v6' : V 6 = a 7 := v6
  have window : Window30 a V := ⟨v3,v4,v5,v6,v7⟩
  obtain ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩ := obsPlan
  have planObs : ObsPlan14 pool token loader vaultAuthority V (bytes 0) (bytes 3) (bytes 2) (bytes 4) (bytes 5)
      vaultBump authorityBump base (fun i => g (TokenIndex30 i)) (fun i => r (TokenIndex30 i)) :=
    ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩
  have planOk := plan_relative30 pool token loader system nativeLoader vaultAuthority raw (bytes 0) (bytes 3)
    (bytes 2) (bytes 4) (bytes 5) vaultBump authorityBump base (fun i => g (TokenIndex30 i))
    (fun i => r (TokenIndex30 i)) inputs fixed distinct tokenKey amount mintBinding tokenBinding masterBytes rent planObs
  have settleOk := settle_relative30 pool token loader system nativeLoader vaultAuthority raw distinct tokenKey fixed
    cells lamports base runtime (bytes 3) (bytes 4) (bytes 5)
    (by simpa [V,V30,Accounts13,Raw8R,Map8_30] using mctor) (by simpa [V,V30,Accounts13,Raw8R,Map8_30] using sctor)
    vctor tokenId (fun i : Fin 8 => back (BackMap30 i)) obsSettle
  have prepareOk := prepareOf (bytes 1) systemId nativeId cloneRow keyBytes1 exempt pageBump obsCreate
  have createOk := createOf (bytes 1) systemId nativeId cloneRow pageBump obsCreate
  obtain ⟨wLaneBorrow,wLaneRead,wLane,wPage⟩ := obsWrite
  have writeOk := write_rollover30 a inputs pageBump prefixBytes (g 1) (r 1) laneImage sequenceEq
    wLaneBorrow wLaneRead prefixOk wLane wPage
  have handlerOk := handler_rollover30 solana pool a OneData10 rent runtime runtime runtime inputs pageBump
    (Plan14 token V) 8256#usize loadOk notNative selectOk planOk prepareOk settleOk writeOk
  have ours : SourceSites26 pool .rollover a OneData10 inputs .CreateOrAllocateSystemOwned pageBump
      (Plan14 token V) (Array.to_slice prefixBytes) :=
    ⟨loadOk,1#u64,selectOk,⟨rent,planOk⟩,prefixBytes,by rw [sequenceEq]; exact prefixOk,rfl⟩
  have sBorrow : solana_account_info.AccountInfo.try_borrow_data (a 5) = .ok (.Ok (g 5),r 5) := by
    rw [← v4']; simpa [TokenIndex30] using bs
  have sRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 5) =
      .ok (AspisRefine.BorrowFix10.TokenImage10 base token (Head14 (bytes 3) (bytes 4)) 1#u8).copied_data.deref := by
    simpa [TokenIndex30] using rs
  have vBorrow : solana_account_info.AccountInfo.try_borrow_data (a 7) = .ok (.Ok (g 7),r 7) := by
    rw [← v6']; simpa [TokenIndex30] using bv
  have vRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 7) =
      .ok (AspisRefine.BorrowFix10.TokenImage10 base token (Head14 (bytes 3) (bytes 5)) 0#u8).copied_data.deref := by
    simpa [TokenIndex30] using rv
  have hs : Settle26 (layout26 .rollover) a = SettlementSlice10 V := settle30_eq pool token loader system nativeLoader raw
  have copySdk : account_write.invoke_copy_two_v1 (Plan14 token V).instruction
      (Settle26 (layout26 .rollover) a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)),
         VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5)))) := by
    rw [hs]; exact obsSettle.2.2.2.2.2
  have nextEmpty : (cells (a 3).data).val = [] := by
    have h : cells (a 3).data = images 3 := cells_at30 a images handlesA 3
    rw [h]
    simp [images,EntryImages30]
  have ante := rollover_antecedent40r system
    ⟨pool,token,a,V,cells,lamports,base,rest,lam,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,leg⟩
    distinct window rest rfl fixed programsDifferent systemTokenRow systemId owner1 owner2 owner3 owner7
    carried cloneRow (legf systemId _) (g 5) (g 7) (g 1) (r 5) (r 7) (r 1) sBorrow sRead vBorrow vRead laneImage
    wLaneBorrow wLaneRead laneCounter nextEmpty lengths emptyTable balances tokenId heightSdk topSdk inputs
    pageBump ours rfl copySdk rent runtime runtime handlerOk
  have asRefOk : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 1).key =
      .ok (Array.to_slice (bytes 1)) := (five_premises_from_fixed14 fixed).2.2.2.2 (a 1).key (bytes 1) keyBytes1
  have extras := extras40r system
    ⟨pool,token,a,V,cells,lamports,base,rest,lam,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,leg⟩
    distinct (systemTokenRow system token systemId tokenId) owner3 (legf systemId _) OneData10 inputs pageBump
    (Array.to_slice (bytes 1)) loadOk selectOk asRefOk createOk
  obtain ⟨anteMain,anteFrames,anteBodies⟩ := ante
  exact ⟨handlerOk,⟨anteMain,poolNotSystem,extras.1,extras.2.1,extras.2.2,
    (systemTokenRow system token systemId tokenId).symm⟩,anteFrames,anteBodies,loadOk,selectOk,asRefOk⟩

#print axioms rollover_whole40r
end AspisRefine.BorrowFix40R
end
