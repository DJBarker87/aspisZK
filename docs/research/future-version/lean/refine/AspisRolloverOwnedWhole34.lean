import AspisRolloverOwnedAntecedent34
import AspisRolloverWitness30

/-! Round 34, the witness. One eleven-account tuple (real deployment keys supplied as
hypotheses, the next page owned by the pool and holding 8256 zero bytes as the
preparation leaves it) for every premise of `deposit_layer1_34`:
`HandlerSuccess34`, `Antecedent34` (hence `Antecedent26 .rollover` and
`PageProgramOwned34`) and `CpiFrames26 root`, together with the finite consistency
check of the observation list `Obs34`. The hypotheses are listed in the record by
class. No System builder, no candidate row S, no statement about an opaque function
beyond the adopted rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
open AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem handler_rollover34 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
    (load : pair_forest.load_deposit_inputs_v1 pool (Entry30 a) data = .ok (.Ok inputs))
    (notNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
    (select : pair_forest.select_deposit_page_mode_v1 pool (Entry30 a) (a 1) (a 2)
      inputs.lane inputs.append.root_sequence false =
      .ok (.Ok (.FreshRollover .ProgramOwnedZeroed 1#u64 bump,4#usize,11#usize)))
    (planOk : pair_forest.plan_deposit_transfer_v1 pool (Entry30 a) inputs 4#usize 11#usize false rent = .ok (.Ok (.Spl plan)))
    (prepare : pair_forest.prepare_deposit_writable_page_v1 inst pool (Entry30 a) (a 1) (a 2)
      (.FreshRollover .ProgramOwnedZeroed 1#u64 bump) false 4#usize rent runtime = .ok (.Ok (3#usize,none,none),runtime))
    (settle : pair_forest.settle_deposit_transfer_v1 inst pool runtime (Entry30 a) 4#usize (.Spl plan) =
      .ok (.Ok (),runtimeOut))
    (writes : pair_forest.write_deposit_accounts_v1 (Entry30 a) 3#usize none
      (.FreshRollover .ProgramOwnedZeroed 1#u64 bump) inputs = .ok (.Ok ())) :
    pair_forest.process_pair_forest_deposit_with_runtime_v1 inst pool (Entry30 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := by
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
  simp only [load,bind_ok]
  simp only [entry30_lane,entry30_page,notNative,bind_ok,select]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok]
  rw [planOk]
  simp only [bind_ok]
  rw [prepare]
  simp only [bind_ok]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok,pair_forest.adjust_deposit_transfer_plan_v1]
  rw [settle]
  simp only [bind_ok]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok]
  rw [writes]
  simp only [bind_ok]

theorem rollover_owned_witness34
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump0 pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports)
    (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token)
    (distinct : Distinct30 (Accounts34 pool token loader system nativeLoader raw))
    (tokenKey : (raw 8).key = token) (systemKey : (raw 10).key = system)
    (nonzeroKeys : NonzeroKeyDomain30 token (Accounts34 pool token loader system nativeLoader raw))
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt30
      (Accounts34 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts34 pool token loader system nativeLoader raw
    let V := V30 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    inputs.lane.tree.next_leaf_index = 255#u64 ∧
    let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump inputs.lane.tree
    let pageImage := CurrentPage30 (bytes 1) ZeroDigest11 inputs.lane.tree.root
    let images := EntryImages34 token base bytes masterImage laneImage pageImage
    let cells := Cells30 a images
    let c : Ctx30 := ⟨pool,token,a,V,cells,lamports,base,rest,0#u64,0#u64,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,
      EntryInstruction30 pool a⟩
    let root := OwnedRoot34 c
    ObsConsistent34 pool token loader system nativeLoader vaultAuthority zero rent a V bytes images g r lamports
      back inputs prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump0 vaultBump authorityBump
      pageBump ∧
    (∀ i : Fin 11, cells (a i.val).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero V i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs34 pool token loader system nativeLoader vaultAuthority rent a V (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump0 pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes
       cells lamports base g r back →
     HandlerSuccess34 pool a rent runtime runtime ∧
     Antecedent34 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction30 pool a) 1#usize 1#usize ∧
     CpiFrames26 root) := by
  dsimp only
  let a := Accounts34 pool token loader system nativeLoader raw
  let V := V30 pool token loader raw
  have uniqueA : Function.Injective (fun i : Fin 11 => (a i.val).key) := by
    intro i j h; apply Fin.ext; exact distinct i.val j.val i.isLt j.isLt h
  have handlesA : Function.Injective (fun i : Fin 11 => (a i.val).data) :=
    data_handles_distinct30 a g separation uniqueA
  have refGuardsDistinct : Function.Injective g := ref_guards_distinct30 a g separation uniqueA
  obtain ⟨zero,bytes,zeroCtor,zeroBytes,returned,checked⟩ :=
    obs_consistent34 pool token loader system nativeLoader vaultAuthority V a fixed keyReturnTotality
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
  have nzM := nz 0 (by simpa [KeyRoles14,a,V,V30,Accounts13,Raw8R,Map8_30,Accounts34,Accounts30] using nzkey.1)
  have nzT := nz 2 (by simpa [KeyRoles14] using nzkey.2.2)
  have nzMint := nz 3 (by simpa [KeyRoles14,a,V,V30,Accounts13,Raw8R,Map8_30,Accounts34,Accounts30] using nzkey.2.1)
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
    load_relative34 pool token loader system nativeLoader raw (bytes 0) (bytes 3) (bytes 2)
      deployment registry authority binding masterBump laneBump fixed nonzero
      AspisRefine.PoolHash3.master_codec3 AspisRefine.PoolHash2.note_commitment_success
      AspisRefine.PoolHash2.deposit_lane_success AspisRefine.PoolHash2.single_output_success chunks
  have sequenceEq : inputs.append.root_sequence = 256#u64 := by
    apply UScalar.eq_of_val_eq; simpa using sequence
  let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump inputs.lane.tree
  let pageImage := CurrentPage30 (bytes 1) ZeroDigest11 inputs.lane.tree.root
  let images := EntryImages34 token base bytes masterImage laneImage pageImage
  let cells := Cells30 a images
  have keyBytes1 : solana_pubkey.Pubkey.to_bytes (a 1).key = .ok (bytes 1) := returned 1
  obtain ⟨prefixBytes,prefixOk,_⟩ := AspisRefine.PoolHash30.prefix_one30 (a 1).key (bytes 1) keyBytes1 1#u64 256#u64
    inputs.append.root
  refine ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,masterValue,indexEq,
    checked rent images g r lamports back inputs prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump0 vaultBump authorityBump pageBump
      uniqueA refGuardsDistinct handlesA,
    cells_at30 a images handlesA,returned,?_⟩
  intro carried cloneRow obs
  obtain ⟨obsLoad,obsSelect,obsPlan,obsSettle,obsPrepare,obsWrite,lengths,emptyTable,balances,heightSdk,topSdk,
    systemId,nativeId,notNative⟩ := obs
  have loadOk := load (g 0) (g 1) (r 0) (r 1) obsLoad
  have owner1 : (a 1).owner = pool := by simp [a,Accounts34,Accounts30]
  have owner2 : (a 2).owner = pool := by simp [a,Accounts34,Accounts30]
  have owner3 : (a 3).owner = pool := by simp [a,Accounts34,Accounts30]
  have owner7 : (a 7).owner = token := by simp [a,Accounts34,Accounts30]
  have selectOk := select_rollover34 fixed pool a inputs.lane inputs.append.root_sequence (bytes 1)
    ZeroDigest11 pageBump0 pageBump zero_canonical11 rootCanonical indexEq sequenceEq
    owner2 (by simp [a,Accounts34,Accounts30]) (by simp [a,Accounts34,Accounts30]) (by simp [a,Accounts34,Accounts30])
    owner3 (by simp [a,Accounts34,Accounts30]) (by simp [a,Accounts34,Accounts30]) (by simp [a,Accounts34,Accounts30])
    (g 2) (g 3) (r 2) (r 3) obsSelect
  have masterBytes : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok (bytes 0) := by
    have h := obsLoad.2.2.1
    rw [poolBinding] at h
    exact h
  have mintBinding : inputs.master.identity.asset_mint = bytes 3 := by rw [masterValue]; rfl
  have tokenBinding : inputs.master.identity.token_program = bytes 2 := by rw [masterValue]; rfl
  obtain ⟨v0,v1,v3,v4,v5,v6,v7⟩ := view34_at pool token loader system nativeLoader raw
  have v4' : V 4 = a 5 := v4
  have v6' : V 6 = a 7 := v6
  have window : Window30 a V := ⟨v3,v4,v5,v6,v7⟩
  obtain ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩ := obsPlan
  have planObs : ObsPlan14 pool token loader vaultAuthority V (bytes 0) (bytes 3) (bytes 2) (bytes 4) (bytes 5)
      vaultBump authorityBump base (fun i => g (TokenIndex30 i)) (fun i => r (TokenIndex30 i)) :=
    ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩
  have planOk := plan_relative34 pool token loader system nativeLoader vaultAuthority raw (bytes 0) (bytes 3)
    (bytes 2) (bytes 4) (bytes 5) vaultBump authorityBump base (fun i => g (TokenIndex30 i))
    (fun i => r (TokenIndex30 i)) inputs rent fixed distinct tokenKey amount mintBinding tokenBinding masterBytes planObs
  have settleOk := settle_relative34 pool token loader system nativeLoader vaultAuthority raw distinct tokenKey fixed
    cells lamports base runtime (bytes 3) (bytes 4) (bytes 5)
    (by simpa [V,V30,Accounts13,Raw8R,Map8_30] using mctor) (by simpa [V,V30,Accounts13,Raw8R,Map8_30] using sctor)
    vctor tokenId (fun i : Fin 8 => back (BackMap30 i)) obsSettle
  have prepareOk := prepare_rollover34 solana fixed pool token loader system nativeLoader raw pageBump rent runtime
    (g 3) (r 3) (lamports (a 3).lamports) systemKey systemId nativeId obsPrepare
  obtain ⟨wLaneBorrow,wLaneRead,wLane,wPage⟩ := obsWrite
  obtain ⟨pageBorrow,pageRead,-,-⟩ := obsPrepare
  have writeOk := write_rollover34 a inputs pageBump prefixBytes (g 1) (g 3) (r 1) (r 3) laneImage sequenceEq
    wLaneBorrow wLaneRead pageBorrow pageRead prefixOk wLane wPage
  have handlerOk := handler_rollover34 solana pool a OneData10 rent runtime runtime inputs pageBump
    (Plan14 token V) loadOk notNative selectOk planOk prepareOk settleOk writeOk
  have ours : SourceSites26 pool .rollover a OneData10 inputs .ProgramOwnedZeroed pageBump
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
  have hs : Settle26 (layout26 .rollover) a = SettlementSlice10 V := settle34_eq pool token loader system nativeLoader raw
  have copySdk : account_write.invoke_copy_two_v1 (Plan14 token V).instruction
      (Settle26 (layout26 .rollover) a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)),
         VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5)))) := by
    rw [hs]; exact obsSettle.2.2.2.2.2
  have nextZero : cells (a 3).data = Array.to_slice (zeroBytes3 8256#usize) := by
    have h : cells (a 3).data = images 3 := cells_at30 a images handlesA 3
    rw [h]
    simp [images,EntryImages34]
  have ante := owned_antecedent34 system
    ⟨pool,token,a,V,cells,lamports,base,rest,0#u64,0#u64,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,
      EntryInstruction30 pool a⟩
    distinct window rest rfl fixed programsDifferent systemId owner1 owner2 owner3 owner7
    carried cloneRow (g 5) (g 7) (g 1) (r 5) (r 7) (r 1) sBorrow sRead vBorrow vRead laneImage wLaneBorrow
    wLaneRead laneCounter nextZero lengths emptyTable balances tokenId heightSdk topSdk inputs pageBump ours rfl
    copySdk rent runtime runtime handlerOk
  exact ⟨handlerOk,ante.1,ante.2⟩

#print axioms handler_rollover34
#print axioms rollover_owned_witness34
end AspisRefine.BorrowFix34
end
