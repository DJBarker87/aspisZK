import AspisGenesisSeparation28

/-! Round 28, the deliverable theorem. See AspisGenesisWitness28 for the
definitions and the statement of what is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix28
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem genesis_whole_and_consistent28
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (g : Fin 10 → Guard14) (r : Fin 10 → Release14)
    (back : Fin 10 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (poolNotSystem : pool ≠ system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (distinct : Distinct28 (Accounts28 pool token loader system nativeLoader raw))
    (tokenKey : (raw 7).key = token) (systemKey : (raw 9).key = system)
    (nonzeroKeys : NonzeroKeyDomain28 token raw)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt28
      (Accounts28 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts28 pool token loader system nativeLoader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump
      (AspisRefine.PoolHash27.GenesisTree27 empty)
    let images := EntryImages28 token base bytes masterImage laneImage
    let cells := Cells28 a images
    let root := GenesisRoot28 pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) inputs.next_lane_image prefixBytes
    ObsConsistent28 pool token loader system nativeLoader vaultAuthority zero rent a bytes images g r lamports back
      inputs prefixBytes
      (SourceCopy10 token (View8 a) cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token (View8 a) cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump ∧
    (∀ i : Fin 10, cells (a i.val).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero (View8 a) i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs28 pool token loader system nativeLoader vaultAuthority rent a (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes cells lamports
       base g r back →
     HandlerSuccess28 pool a rent runtime runtime ∧
     Antecedent26 .genesis pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction28 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧ SystemBodies26 system root) := by
  dsimp only
  let a := Accounts28 pool token loader system nativeLoader raw
  have uniqueA : Function.Injective (fun i : Fin 10 => (a i.val).key) := by
    intro i j h; apply Fin.ext; exact distinct i.val j.val i.isLt j.isLt h
  have handlesA : Function.Injective (fun i : Fin 10 => (a i.val).data) :=
    data_handles_distinct28 a g separation uniqueA
  have refGuardsDistinct : Function.Injective g := ref_guards_distinct28 a g separation uniqueA
  obtain ⟨zero,bytes,zeroCtor,zeroBytes,returned,checked⟩ :=
    obs_consistent28 pool token loader system nativeLoader vaultAuthority a fixed keyReturnTotality
  have nzkey := nonzeroKeys zero zeroCtor
  have nz : ∀ i : Fin 7, KeyRoles14 token vaultAuthority zero (View8 a) i ≠ zero →
      (bytes i).val ≠ List.replicate 32 (0#u8) := by
    intro i different equal
    have arrayEqual : bytes i = Array.repeat 32#usize (0#u8) := by
      apply Aeneas.Std.Array.ext
      simpa [Array.repeat] using equal
    have ctor := fixed.2.1.1 _ _ (returned i)
    rw [arrayEqual] at ctor
    exact different (Result.ok_injective (ctor.symm.trans zeroCtor))
  have nzM := nz 0 (by simpa [KeyRoles14,a,View8,Accounts28] using nzkey.1)
  have nzT := nz 2 (by simpa [KeyRoles14] using nzkey.2.2)
  have nzMint := nz 3 (by simpa [KeyRoles14,a,View8,Accounts28] using nzkey.2.1)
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
    load_relative28 pool token loader system nativeLoader raw (bytes 0) (bytes 3) (bytes 2)
      deployment registry authority binding masterBump laneBump fixed nonzero
      AspisRefine.PoolHash3.master_codec3 AspisRefine.PoolHash2.note_commitment_success
      AspisRefine.PoolHash2.deposit_lane_success AspisRefine.PoolHash2.single_output_success chunks
  let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump
    (AspisRefine.PoolHash27.GenesisTree27 empty)
  let images := EntryImages28 token base bytes masterImage laneImage
  let cells := Cells28 a images
  have keyBytes1 : solana_pubkey.Pubkey.to_bytes (a 1).key = .ok (bytes 1) := returned 1
  obtain ⟨prefixBytes,prefixOk,prefixVal⟩ := AspisRefine.PoolHash27.prefix_two27 (a 1).key (bytes 1) keyBytes1
    inputs.lane.tree.root inputs.append.root
  refine ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,masterValue,
    checked rent images g r lamports back inputs prefixBytes _ _ pageBump vaultBump authorityBump
      uniqueA refGuardsDistinct handlesA,
    cells_at28 a images handlesA,returned,?_⟩
  intro carried cloneRow obs
  obtain ⟨obsLoad,obsSelect,obsPrepare,obsPlan,obsSettle,obsWrite,lengths,emptyTable,balances,heightSdk,topSdk,
    systemId,nativeId,notNative⟩ := obs
  have loadOk := load (g 0) (g 1) (r 0) (r 1) obsLoad
  have owner1 : (a 1).owner = pool := by simp [a,Accounts28]
  have owner2 : (a 2).owner = pool := by simp [a,Accounts28]
  have owner6 : (a 6).owner = token := by simp [a,Accounts28]
  have signer2 : (a 2).is_signer = false := by simp [a,Accounts28]
  have writable2 : (a 2).is_writable = true := by simp [a,Accounts28]
  have exec2 : (a 2).executable = false := by simp [a,Accounts28]
  have zeroPage := AspisRefine.PoolHash3.page_zero3 (8256#usize)
  have selectOk := select_genesis_zeroed28 pool system a inputs.lane inputs.append.root_sequence
    (AspisRefine.PoolHash3.zeroBytes3 8256#usize) (bytes 1) pageBump zeroPage fixed indexZero poolNotSystem
    owner2 signer2 writable2 exec2 (g 2) (r 2) obsSelect
  have masterBytes : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok (bytes 0) := by
    have h := obsLoad.2.2.1
    rw [poolBinding] at h
    exact h
  have mintBinding : inputs.master.identity.asset_mint = bytes 3 := by rw [masterValue]; rfl
  have tokenBinding : inputs.master.identity.token_program = bytes 2 := by rw [masterValue]; rfl
  have planOk := plan_relative28' pool token loader system nativeLoader vaultAuthority raw (bytes 0) (bytes 3)
    (bytes 2) (bytes 4) (bytes 5) vaultBump authorityBump base (fun i => g (TokenIndex28 i))
    (fun i => r (TokenIndex28 i)) inputs fixed distinct tokenKey amount mintBinding tokenBinding masterBytes rent obsPlan
  obtain ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩ := obsPlan
  have settleOk := settle_relative28' pool token loader system nativeLoader vaultAuthority raw distinct tokenKey fixed
    cells lamports base runtime (bytes 3) (bytes 4) (bytes 5) mctor sctor vctor tokenId
    (fun i : Fin 8 => back (Fin.castLE (by omega) i)) obsSettle
  have prepareOk := prepare_genesis_zeroed28 solana fixed pool token loader system nativeLoader raw pageBump
    (AspisRefine.PoolHash3.zeroBytes3 8256#usize) zeroPage rent runtime (g 2) (r 2) (lamports (a 2).lamports)
    systemKey systemId nativeId obsPrepare
  obtain ⟨wLaneBorrow,wLaneRead,wPageBorrow,wPageRead,wLane,wPage⟩ := obsWrite
  have writeOk := write_genesis_zeroed28 a inputs pageBump prefixBytes (g 1) (g 2) (r 1) (r 2) laneImage
    (AspisRefine.PoolHash3.zeroBytes3 8256#usize) wLaneBorrow wLaneRead wPageBorrow wPageRead prefixOk wLane wPage
  have handlerOk := handler_genesis28 solana pool a OneData10 rent runtime runtime inputs pageBump
    (Plan14 token (View8 a)) loadOk notNative selectOk planOk prepareOk settleOk writeOk
  have hs : Settle26 (layout26 .genesis) a = SettlementSlice10 (View8 a) := settle28_eq a
  have copySdk : account_write.invoke_copy_two_v1 (Plan14 token (View8 a)).instruction
      (Settle26 (layout26 .genesis) a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 token (View8 a) cells lamports base (Head14 (bytes 3) (bytes 4)),
         VaultCopy10 token (View8 a) cells lamports base (Head14 (bytes 3) (bytes 5)))) := by
    rw [hs]; exact obsSettle.2.2.2.2.2
  have ours : SourceSites26 pool .genesis a OneData10 inputs .ProgramOwnedZeroed pageBump
      (Plan14 token (View8 a)) (Array.to_slice prefixBytes) :=
    ⟨loadOk,selectOk,⟨rent,planOk⟩,prefixBytes,prefixOk,rfl⟩
  have ante := genesis_antecedent28 pool token system a distinct cells lamports base rest
    (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5)) laneImage inputs.next_lane_image prefixBytes inputs
    pageBump fixed programsDifferent systemTokenRow systemId owner1 owner2 owner6 carried cloneRow
    (g 4) (g 6) (g 1) (g 2) (r 4) (r 6) (r 1) (r 2)
    (by simpa [TokenIndex28,View8] using bs) (by simpa [TokenIndex28] using rs)
    (by simpa [TokenIndex28,View8] using bv) (by simpa [TokenIndex28] using rv)
    obsLoad.2.2.2.2.1 obsLoad.2.2.2.2.2.1 laneCounter obsSelect.2.2.1 obsSelect.2.2.2.1
    lengths emptyTable balances tokenId heightSdk topSdk ours rfl copySdk rent runtime runtime handlerOk
  exact ⟨handlerOk,ante⟩

#print axioms genesis_whole_and_consistent28
end AspisRefine.BorrowFix28
end
