# Round 18 exact sources and statements

The source text below gives every definition, theorem statement and proof, including all binder and local variable declarations. Declaration locations refer to the source files.

## docs/research/future-version/lean/refine/AspisDepositAdmission18.lean

Source SHA256: `6b1cb5c64bf003cb224369012707b2562aedf08a80a2109e99a6b25e18b4d6d8`.

- 19: `write_preserves_length17m`
- 38: `write_physical_admission17m`

```lean
import AspisDepositSourceBounds17
import AspisDepositCpiFrame18
import AspisDepositTransferChecked16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18m
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix17
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- In-range overwrite with exactly matching payload preserves data length. -/
theorem write_preserves_length17m (info : solana_account_info.AccountInfo)
    (start stop : Usize) (bytes : Slice U8) (b c : PhysicalAccountState)
    (bounds : WriteBounds16 info start stop bytes b)
    (row : WriteAt10 info start stop bytes b c)
    (success : account_write.write_account_data_v1 info start stop bytes = .ok (.Ok ())) :
    (c info.key).copied_data.deref.val.length = (b info.key).copied_data.deref.val.length := by
  have data := (row bounds.1 bounds.2.1 bounds.2.2 success).2.2.1
  rw [data]
  simp only [List.length_append,List.length_take,List.length_drop]
  obtain ⟨ordered,sized,fits⟩ := bounds
  omega

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

/-- The physical write guards follow from the emitted checks and adopted
unpassed-account frame at the one settlement occurrence. -/
theorem write_physical_admission17m
    (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n)
    (frame : TokenFrame17m root) : WritePhysicalAdmission16 pool a data root := by
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  intro inputs header plan append source b c w1 w2 w3 body signers ix shape
  have writes := existing_writes16 pool a data rent runtime runtimeOut inputs header plan
    source.1 source.2.1 source.2.2.1 handler
  obtain ⟨laneLen,pageLen,laneRead,pageRead,lo,ls,lf,ro,rs,rf,fo,fs,ff⟩ :=
    source_write_bounds17 a inputs header append source.2.2.2 writes
  have laneLength := entry_length17 a cells root 1 (1#usize) laneLen carried entryData
    (by simp [EntrySlice10,Slice.index_usize]) laneRead
  have pageLength := entry_length17 a cells root 2 (2#usize) pageLen carried entryData
    (by simp [EntrySlice10,Slice.index_usize]) pageRead
  rw [shape] at frame laneLength pageLength
  change laneLen.val = (b (a 1).key).copied_data.deref.val.length at laneLength
  change pageLen.val = (b (a 2).key).copied_data.deref.val.length at pageLength
  have unchanged := token_frame_at17m _ _ a signers b c w1 w2 w3 body frame
  obtain ⟨i0,h0,p0,x0,source0,built0⟩ := transferChecked16
    (show Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n from
      ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
       entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
       accepted,topOne,allSuccess,handler⟩)
  obtain ⟨_,_,planEq,_⟩ := source_sites_unique10 pool a data i0 inputs h0 header p0 plan x0 append source0 source
  rw [planEq] at built0
  obtain ⟨laneUnpassed,pageUnpassed⟩ := lane_page_unpassed17m token a unique _ _ _ built0
  have laneFrame := unchanged (a 1).key laneUnpassed
  have pageFrame := unchanged (a 2).key pageUnpassed
  obtain ⟨b',c',w1',w2',w3',body',signers',ix',entryProgram,shape',rows,wl,wr,wf⟩ :=
    sites inputs header plan append source
  have shapes := shape'.symm.trans shape
  simp only [Body10,Execution21.call.injEq,Execution21.seq.injEq,Execution21.atom.injEq] at shapes
  have states : b' = b ∧ c' = c ∧ w1' = w1 ∧ w2' = w2 := by aesop
  obtain ⟨hb,hc,hw1,hw2⟩ := states
  rw [hc,hw1] at wl
  rw [hw1,hw2] at wr
  have laneBounds : WriteBounds16 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c := by
    refine ⟨lo,ls,?_⟩
    rw [laneFrame,← laneLength]
    exact lf
  obtain ⟨laneWrite,rootWrite,filledWrite⟩ := write_successes16 a inputs header append source.2.2.2 writes
  have pageDifferent : (a 2).key ≠ (a 1).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have firstFrame := (wl laneBounds.1 laneBounds.2.1 laneBounds.2.2 laneWrite).2.2.2 (a 2).key pageDifferent
  have rootBounds : WriteBounds16 (a 2) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 := by
    refine ⟨ro,rs,?_⟩
    rw [firstFrame,pageFrame,← pageLength]
    exact rf
  have rootLength := write_preserves_length17m _ _ _ _ _ _ rootBounds wr rootWrite
  have filledBounds : WriteBounds16 (a 2) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 := by
    refine ⟨fo,fs,?_⟩
    rw [rootLength,firstFrame,pageFrame,← pageLength]
    exact ff
  exact ⟨laneBounds,rootBounds,filledBounds⟩

#print axioms write_preserves_length17m
#print axioms write_physical_admission17m
end AspisRefine.BorrowFix18m
end
```

## docs/research/future-version/lean/refine/AspisDepositCpiFrame18.lean

Source SHA256: `b738a78eec621b9b0e61c2f8fdbb70f054f654f56dba8b0fc42327db276df695`.

- 19: `TokenFrame17m`
- 26: `token_frame_at17m`
- 38: `transfer_metas18`
- 48: `lane_page_unpassed17m`

```lean
import contracts.RuntimeCpi_unpassedAccountsAt18
import AspisDepositWriteBounds16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18m
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- One application of RuntimeCpi at the first CPI of this execution.
Antecedent16 identifies this node as the one Token settlement call.
No alternative pre/post states are quantified by this hypothesis. -/
def TokenFrame17m (root : Execution21) : Prop :=
  match root with
  | .call _ _ _ _ _ _ (.seq (.call ix infos signers b c true body) _) =>
    let child := Execution21.call ix infos signers b c true body
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 ix infos child
  | _ => True

theorem token_frame_at17m
    (ix entryIx : solana_instruction.Instruction) (a : Fin 8 → solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b c w1 w2 w3 : PhysicalAccountState)
    (body : Execution21)
    (frame : TokenFrame17m (.call entryIx (EntrySlice10 a) [] b w3 true
      (Body10 ix (SettlementSlice10 a) signers b c w1 w2 w3 body))) :
    ∀ key, (∀ m ∈ ix.accounts.val, m.pubkey ≠ key) → c key = b key := by
  have reached : ReachedCall [Execution21.call ix (SettlementSlice10 a) signers b c true body]
      0 ix (SettlementSlice10 a) (.call ix (SettlementSlice10 a) signers b c true body) :=
    ⟨rfl,signers,b,c,body,rfl⟩
  exact frame reached

theorem transfer_metas18 (token source mint vault authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) (ix : solana_instruction.Instruction)
    (built : TransferChecked10 token source mint vault authority amount decimals = .ok ix) :
    ix.accounts.val = [⟨source,false,true⟩,⟨mint,false,false⟩,⟨vault,false,true⟩,⟨authority,true,false⟩] := by
  unfold TransferChecked10 at built
  simp only [lift,bind_ok] at built
  have eq := Result.ok_injective built
  rw [← eq]
  rfl

theorem lane_page_unpassed17m (token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (amount : U64) (decimals : U8) (ix : solana_instruction.Instruction)
    (built : TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key amount decimals = .ok ix) :
    (∀ m ∈ ix.accounts.val, m.pubkey ≠ (a 1).key) ∧
    (∀ m ∈ ix.accounts.val, m.pubkey ≠ (a 2).key) := by
  rw [transfer_metas18 _ _ _ _ _ _ _ _ built]
  constructor <;> intro m member <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals rcases member with rfl | rfl | rfl | rfl
  all_goals intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad

#print axioms token_frame_at17m
#print axioms transfer_metas18
#print axioms lane_page_unpassed17m
end AspisRefine.BorrowFix18m
end
```

## docs/research/future-version/lean/refine/AspisDepositLayer1Statement17m.lean

Source SHA256: `6fcb8badb2ae7203a77d1b7bb1229ce933946df7a3587cdcfd0d982f0cf33ebe`.

- 18: `Statement17m`
- 38: `deposit_layer1_17m`

```lean
import AspisDepositAdmission18
import AspisDepositLayer1Statement16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18m
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Original whole conclusion, with the adopted occurrence frame replacing
the round-16 unproved write-admission premise. -/
def Statement17m : Prop :=
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n →
  TokenFrame17m root →
  LocalPhysical10 pool token (a 6).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
      (plan : vault.LegacyDepositTransferPlanV1) (append : history.RootPageAppendOneV1),
    SourceSites10 pool a data inputs header plan append ∧
    plan.instruction.program_id = token ∧
    plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧
    plan.vault = (a 6).key ∧ plan.authority = (a 5).key ∧
    plan.amount.val = inputs.amount.val ∧
    TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump)

theorem deposit_layer1_17m : Statement17m := by
  intro pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n h frame
  exact deposit_layer1_16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n
    h (write_physical_admission17m h frame)

#print axioms deposit_layer1_17m
end AspisRefine.BorrowFix18m
end
```

## docs/research/future-version/lean/refine/AspisDepositRelativeWitness18.lean

Source SHA256: `316a0acd2cf995e54ccaf2378b6b2121544a0f4984402e5198a54ed5f9c65b2b`.

- 22: `relative_whole_and_consistent17m`

```lean
import AspisDepositRelativeWitness15
import AspisDepositWitnessCounter16
import AspisDepositWitnessFrame18
import AspisDepositLayer1Statement17m

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18m
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.BorrowFix15

/-- The same independently checked relative execution now satisfies the
entire Statement17m antecedent; no extra SDK observation is assumed. -/
theorem relative_whole_and_consistent17m
    (pool token loader vaultAuthority : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality14 : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (unique : Function.Injective (fun i => (raw i).key))
    (tokenKey : (raw 7).key = token) (nonzeroKeys : NonzeroKeyDomain14 token raw)
    (dataHandlesDistinct14 : Function.Injective (fun i => (raw i).data))
    (refGuardsDistinct14 : Function.Injective g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts13 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    let images := EntryImages14 token base bytes masterImage laneImage pageImage
    let cells := Cells14 a images
    let root := WitnessRoot10 pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) inputs.next_lane_image rootBytes
    ObsConsistent13 pool token loader vaultAuthority zero a bytes images g r lamports back inputs rootBytes
      (SourceCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump ∧
    (∀ i, cells (a i).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero a i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs14 pool token loader vaultAuthority a (bytes 0) (bytes 1) (bytes 3) (bytes 2) (bytes 4) (bytes 5)
       pageBump vaultBump authorityBump masterImage laneImage pageImage rootBytes inputs cells lamports base g r back →
     HandlerSuccess10 pool a rent runtime runtime ∧ HypothesesExceptHandler10 pool token a cells lamports root ∧
     Antecedent16 pool token a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction10 pool a) 1#usize 1#usize 1 ∧ TokenFrame17m root ∧
     WritePhysicalAdmission16 pool a OneData10 root) := by
  dsimp only
  obtain ⟨zero,bytes,masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,consistent,atCells,returned,whole⟩ :=
    relative_whole_and_consistent15 pool token loader vaultAuthority raw
      deployment registry authority binding masterBump laneBump pageBump vaultBump authorityBump
      base rest rent runtime lamports g r back fixed keyReturnTotality14 programsDifferent unique
      tokenKey nonzeroKeys dataHandlesDistinct14 refGuardsDistinct14 nonzeroBindings chunks
  refine ⟨zero,bytes,masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,consistent,atCells,returned,?_⟩
  intro carried cloneRow obs
  obtain ⟨handler,hyp⟩ := whole carried cloneRow obs
  have antecedent := witness_antecedent16 pool token _ _ _ _ rent runtime runtime handler hyp
  obtain ⟨i,hdr,p,app,source,built⟩ := transferChecked16 antecedent
  have chosen := chosen_sites10 pool token (Accounts13 pool token loader raw) inputs.next_lane_image rootBytes i hdr p app source
  have built' := built
  have chosenIx := congrArg Prod.fst chosen
  dsimp only [Prod.fst] at chosenIx
  rw [← chosenIx] at built'
  have frame := witness_token_frame17m pool token (Accounts13 pool token loader raw)
    (Cells14 (Accounts13 pool token loader raw) (EntryImages14 token base bytes masterImage laneImage pageImage))
    lamports base rest (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5))
    inputs.next_lane_image rootBytes p.amount p.decimals built'
  exact ⟨handler,hyp,antecedent,frame,write_physical_admission17m antecedent frame⟩

#print axioms relative_whole_and_consistent17m
end AspisRefine.BorrowFix18m
end
```

## docs/research/future-version/lean/refine/AspisDepositWitnessFrame18.lean

Source SHA256: `2703d71a0ad2cebb3a7d00758914ef361be94915018f159c9b42e4866acafa57`.

- 18: `witness_token_frame17m`

```lean
import AspisDepositCpiFrame18
import AspisDepositSatisfier10

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18m
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The round-15 physical trace already leaves every unpassed account
unchanged at the CPI. This is independent of all SDK success observations. -/
theorem witness_token_frame17m (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize)
    (amount : U64) (decimals : U8)
    (built : TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key amount decimals =
      .ok (Chosen10 pool token a lane pageRoot).1) :
    TokenFrame17m (WitnessRoot10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot) := by
  intro reached key unpassed
  rw [transfer_metas18 _ _ _ _ _ _ _ _ built] at unpassed
  have sourceDifferent : key ≠ (a 4).key :=
    Ne.symm (unpassed ⟨(a 4).key,false,true⟩ (by simp))
  have vaultDifferent : key ≠ (a 6).key :=
    Ne.symm (unpassed ⟨(a 6).key,false,true⟩ (by simp))
  change CpiAfter10 token a cells lamports base rest sourceHead vaultHead key =
    EntryWorld10 a cells lamports rest key
  simp only [CpiAfter10,CopiesPost10,if_neg sourceDifferent,if_neg vaultDifferent]

#print axioms witness_token_frame17m
end AspisRefine.BorrowFix18m
end
```

## docs/research/future-version/lean/refine/AspisWithdrawComputationCorrection18.lean

Source SHA256: `3d982b596806a8725fca8c1fb0247af1a76d7026765d33537a238677a4557fd1`.

- 26: `WithdrawalRequestBoundedGoal18`
- 36: `NextLaneRowGoal18`
- 50: `OneBytes18`
- 51: `BadAnchorPublic18`
- 54: `bad_anchor_domain18`
- 58: `bad_anchor_rejects18`
- 75: `request_domain_counterexample18`

```lean
import AspisWithdrawComputationGoals18
import AspisPoolRequestRoundtrip
import contracts.CoreOptionResultCombinators_poolOptionU64Eq18

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


open AspisRefine.BorrowFix11 AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix18m



open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix15

def WithdrawalRequestBoundedGoal18 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (profile release program : Array U8 32#usize) (p : WithdrawalPublic18),
  NonzeroBytes18 profile → NonzeroBytes18 release → NonzeroBytes18 program → PublicDomain18 p → p.anchor_sequence.val ≤ 1048576 →
  let request : Request18 := ⟨profile,release,program,.Withdrawal p⟩
  ∃ bytes : Array U8 320#usize,
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request = .ok (.Ok bytes) ∧
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      (Array.to_slice bytes) = .ok (.Ok request)

def NextLaneRowGoal18 : Prop :=
  AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18 →
  ∀ (lane : Lane12) (result : TerminalResult18) (empty : EmptyRoots12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty →
    lane.tree.next_leaf_index.val < 1048576 →
    result.verified_afterstate.next_pair_index.val = lane.tree.next_leaf_index.val + 1 →
    FrontierShape12 result.verified_afterstate.next_pair_index result.verified_afterstate.next_frontier empty →
    ∃ next : Lane12, pair_forest.next_pair_forest_lane_v1 lane result = .ok (.Ok next) ∧
      next.master = lane.master ∧ next.bump = lane.bump ∧ next.lane_id = lane.lane_id ∧
      next.tree.next_leaf_index = result.verified_afterstate.next_pair_index ∧
      next.tree.root = result.verified_afterstate.next_root ∧
      next.tree.frontier = result.verified_afterstate.next_frontier


def OneBytes18 : Array U8 32#usize := Array.make 32#usize (1#u8 :: List.replicate 31 (0#u8))
def BadAnchorPublic18 : WithdrawalPublic18 :=
  ⟨OneBytes18,OneBytes18,1048577#u64,ZeroDigest11,ZeroDigest11,1#u32,1#u32,OneBytes18,ZeroDigest11⟩

theorem bad_anchor_domain18 : PublicDomain18 BadAnchorPublic18 := by
  refine ⟨?_,?_,?_,by decide,zero_canonical11,zero_canonical11,zero_canonical11,by decide,by decide⟩
  all_goals simp [NonzeroBytes18,BadAnchorPublic18,OneBytes18,Array.make_val]

theorem bad_anchor_rejects18 :
    aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 BadAnchorPublic18 =
      .ok (.Err aspis_statement.pool_v1.payment_relation.PoolV1PaymentStatementFormatError.InvalidAnchorSequence) := by
  have capacity : aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY = .ok (1048576#u64) := by
    simp only [aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY,
      aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,HShiftLeft.hShiftLeft,
      UScalar.shiftLeft_UScalar,UScalar.shiftLeft,UScalar.ofNatCore_val_eq,
      UScalarTy.U64_numBits_eq,Nat.reduceLT,ite_true]
    congr 1
  simp [aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1,
    aspis_statement.pool_v1.payment_relation.withdrawal_common,
    aspis_statement.pool_v1.payment_relation.validate_common,BadAnchorPublic18,OneBytes18,capacity,
    core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.IntoFrom.into,core.convert.FromSame,pure,lift,bind_tc_eq]

theorem request_domain_counterexample18
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) : ¬ WithdrawalRequestGoal18 := by
  intro target
  have nz : NonzeroBytes18 OneBytes18 := by simp [NonzeroBytes18,OneBytes18,Array.make_val]
  obtain ⟨bytes,encoded,decoded⟩ := target
    row OneBytes18 OneBytes18 OneBytes18 BadAnchorPublic18 nz nz nz bad_anchor_domain18
  obtain ⟨_,_,_,payment,paymentEncoded⟩ := request_encode_calls _ _ encoded
  have valid := withdrawal_encode_validated BadAnchorPublic18 payment paymentEncoded
  rw [bad_anchor_rejects18] at valid
  cases Result.ok_injective valid

#print axioms WithdrawalRequestBoundedGoal18
#print axioms NextLaneRowGoal18
#print axioms bad_anchor_domain18
#print axioms bad_anchor_rejects18
#print axioms request_domain_counterexample18
end AspisRefine.BorrowFix18
end
```

## docs/research/future-version/lean/refine/AspisWithdrawComputationGoals18.lean

Source SHA256: `428c496f6cd436d6544a054af885d9c6827d96a0860b34246ad715337f5fdd5b`.

- 25: `WithdrawalPublic18`
- 26: `Request18`
- 27: `Checkpoint18`
- 28: `TerminalResult18`
- 30: `NonzeroBytes18`
- 33: `PublicDomain18`
- 40: `WithdrawalRequestGoal18`
- 51: `HintSplitGoal18`
- 58: `CheckpointCodecGoal18`
- 69: `TerminalResultCodecGoal18`
- 77: `MarkerEncodingGoal18`
- 84: `MarkerPackGoal18`
- 91: `NextLaneGoal18`
- 105: `CheckpointBoundary18`
- 110: `inherited_computation_targets18`

```lean
import AspisWithdrawLayer2Plug18
import AspisDepositRelativeWitness15

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


open AspisRefine.BorrowFix11 AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix18m



open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix15

abbrev WithdrawalPublic18 := aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1
abbrev Request18 := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1
abbrev Checkpoint18 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1
abbrev TerminalResult18 := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1

def NonzeroBytes18 (b : Array U8 32#usize) : Prop := b.val ≠ List.replicate 32 (0#u8)

/-- Exact public domain, including the corrected VALUE_LIMIT, for an encoder. -/
def PublicDomain18 (p : WithdrawalPublic18) : Prop :=
  NonzeroBytes18 p.pool ∧ NonzeroBytes18 p.deployment_domain ∧
  NonzeroBytes18 p.destination_token_account ∧ p.asset_id.val < 2147483647 ∧
  CanonicalWords11 p.anchor_root ∧ CanonicalWords11 p.nullifier ∧
  CanonicalWords11 p.change_commitment ∧ 0 < p.amount.val ∧ p.amount.val < 1073741824

/-- Row-relative pure codec target; it contains no account or runtime input. -/
def WithdrawalRequestGoal18 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (profile release program : Array U8 32#usize) (p : WithdrawalPublic18),
  NonzeroBytes18 profile → NonzeroBytes18 release → NonzeroBytes18 program → PublicDomain18 p →
  let request : Request18 := ⟨profile,release,program,.Withdrawal p⟩
  ∃ bytes : Array U8 320#usize,
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request = .ok (.Ok bytes) ∧
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      (Array.to_slice bytes) = .ok (.Ok request)

/-- Pure bump-suffix computation, independent of any request decoder. -/
def HintSplitGoal18 : Prop :=
  ∀ (request : Array U8 320#usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1),
    ∃ wire : Slice U8,
      wire.val = request.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
      pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (Array.to_slice request,hints))

/-- A retained checkpoint codec. The lane-sequence capacity is explicit. -/
def CheckpointCodecGoal18 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ c : Checkpoint18, NonzeroBytes18 c.master → NonzeroBytes18 c.deployment_domain →
    CanonicalWords11 c.global_root → (∀ n ∈ c.lane_sequences.val, n.val ≤ 1048576) →
    ∃ bytes : Array U8 192#usize,
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok bytes) ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
        (Array.to_slice bytes) = .ok (.Ok c)

/-- Partial inverse only: the successful encoder precursor is a plain
computation, not an SDK or handler-success hypothesis. -/
def TerminalResultCodecGoal18 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (result : TerminalResult18) (bytes : Array U8 792#usize),
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok bytes) →
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice bytes) = .ok (.Ok result)

/-- The same successful plain marker validator feeds its encoder. -/
def MarkerEncodingGoal18 : Prop :=
  ∀ marker : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1,
    aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker marker = .ok (.Ok ()) →
    ∃ bytes : Array U8 208#usize,
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker marker = .ok (.Ok bytes)

/-- Marker seed packing is arithmetic on 32 bytes, separate from SHA and UTF8. -/
def MarkerPackGoal18 : Prop :=
  ∀ digest : Array U8 32#usize, ∃ seed : Array U8 32#usize,
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧
    ∀ x ∈ seed.val, x.val < 128

/-- Next-lane update on plain source values, with exact increment and frontier.
This is not the SDK-bearing authenticated-result validator. -/
def NextLaneGoal18 : Prop :=
  ∀ (lane : Lane12) (result : TerminalResult18) (empty : EmptyRoots12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty →
    lane.tree.next_leaf_index.val < 1048576 →
    result.verified_afterstate.next_pair_index.val = lane.tree.next_leaf_index.val + 1 →
    FrontierShape12 result.verified_afterstate.next_pair_index result.verified_afterstate.next_frontier empty →
    ∃ next : Lane12, pair_forest.next_pair_forest_lane_v1 lane result = .ok (.Ok next) ∧
      next.master = lane.master ∧ next.bump = lane.bump ∧ next.lane_id = lane.lane_id ∧
      next.tree.next_leaf_index = result.verified_afterstate.next_pair_index ∧
      next.tree.root = result.verified_afterstate.next_root ∧
      next.tree.frontier = result.verified_afterstate.next_frontier

/-- Exact first missing successful checkpoint helper for the selected entry.
This is an environment frontier, explicitly excluded from closed targets. -/
def CheckpointBoundary18 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (c : Checkpoint18) : Prop :=
  pair_forest.decode_terminal_checkpoint_box_v1 pool (a 0).key (a 1) = .ok (.Ok c)

/-- Reuse the nine discharged deposit computations rather than an unchanged replay. -/
theorem inherited_computation_targets18 : AspisRefine.BorrowFix14.Closed14 := closed_targets15

#print axioms WithdrawalRequestGoal18
#print axioms HintSplitGoal18
#print axioms CheckpointCodecGoal18
#print axioms TerminalResultCodecGoal18
#print axioms MarkerEncodingGoal18
#print axioms MarkerPackGoal18
#print axioms NextLaneGoal18
#print axioms CheckpointBoundary18
#print axioms inherited_computation_targets18
end AspisRefine.BorrowFix18
end
```

## docs/research/future-version/lean/refine/AspisWithdrawConsumer18.lean

Source SHA256: `4e9d6398aa191649aff7280882306b5e40f8d50f8ea64b85d99c73e7470becdb`.

- 22: `deposit_then_withdraw_proved_consumer18`
- 67: `withdraw_layer2_with_debit18`

```lean
import AspisWithdrawSequencePlug18

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


open AspisRefine.BorrowFix11 AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix18m



theorem deposit_then_withdraw_proved_consumer18
    (withdraw : Statement18)
    (pool token : solana_pubkey.Pubkey) (aD : Fin 8 → solana_account_info.AccountInfo)
    (dataD : Slice U8) (rentD : solana_rent.Rent) (runtimeD runtimeOutD : processor.SolanaPoolCpiRuntimeV1)
    (cellsD : PoolCellBytes) (lamportsD : PoolCellLamports) (rootD : Execution21)
    (entryIxD : solana_instruction.Instruction) (depthD topD : Usize) (nD : Nat)
    (hD : Antecedent16 pool token aD dataD rentD runtimeD runtimeOutD cellsD lamportsD rootD entryIxD depthD topD nD)
    (frameD : TokenFrame17m rootD)
    (systemD : solana_pubkey.Pubkey) (tD : ObservedTransaction13) (rssD : List (List Receipt1))
    (systemDifferentD : systemD ≠ token)
    (preprocessD : AspisContracts.RUNTIME_CUSTODY21.preprocess13 systemD tD.1)
    (committedD : tD.1.committed = true)
    (rootEnumerationD : tD.1.instructions = tD.2.map Prod.fst)
    (soleRootD : tD.2.map Prod.fst = [rootD])
    (threadingD : Thread21 tD.1.instructions tD.1.entry tD.1.tentative)
    (receiptAssemblyD : rssD = tD.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPoolD : PoolCalls11 pool rootD = 1)
    (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1)
    (sameVault : (aD 6).key = (a 12).key) (successor : t.1.before = tD.1.after) :
    PhysicalTransaction pool token (a 12).key tD rssD ∧
    PhysicalTransaction pool token (a 12).key t rss ∧
    SolvencyConclusion4 pool token (a 12).key [rssD,rss] tD.1.before t.1.after ∧
    ∃ amount : Nat, 0 < amount ∧ debits16 pool token (a 12).key rss.flatten = amount := by
  obtain ⟨pd,pw,solvency⟩ := deposit_then_withdraw_layer2_plug18 deposit_layer1_17m withdraw pool token aD dataD rentD runtimeD runtimeOutD cellsD lamportsD rootD entryIxD depthD topD nD
    hD frameD systemD tD rssD systemDifferentD preprocessD committedD rootEnumerationD soleRootD threadingD
    receiptAssemblyD onlyPoolD a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h
    system t rss systemDifferent preprocess committed rootEnumeration soleRoot threading receiptAssembly onlyPool
    sameVault successor
  exact ⟨pd,pw,solvency,withdraw_debit_positive18 withdraw pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h t rss soleRoot receiptAssembly⟩

theorem withdraw_layer2_with_debit18 (layer1 : Statement18)
    (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1) :
    PhysicalTransaction pool token (a 12).key t rss ∧
    SolvencyConclusion4 pool token (a 12).key [rss] t.1.before t.1.after ∧
    ∃ amount : Nat, 0 < amount ∧ debits16 pool token (a 12).key rss.flatten = amount := by
  obtain ⟨physical,solvency⟩ := withdraw_layer2_plug18 layer1 pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h system t rss systemDifferent preprocess committed
    rootEnumeration soleRoot threading receiptAssembly onlyPool
  exact ⟨physical,solvency,withdraw_debit_positive18 layer1 pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h t rss soleRoot receiptAssembly⟩

#print axioms deposit_then_withdraw_proved_consumer18
#print axioms withdraw_layer2_with_debit18
end AspisRefine.BorrowFix18
end
```

## docs/research/future-version/lean/refine/AspisWithdrawEncodingGoals18.lean

Source SHA256: `ba22a8750e622c4d3b0a480355525f53c3ed5cb1f58554d2cf7e59a520c2a053`.

- 11: `ResultEncodingGoal18`
- 17: `AuthenticatedLaneEncodingGoal18`
- 25: `request_roundtrip_on_image18`

```lean
import AspisWithdrawComputationCorrection18

/-! Remaining plain encoding targets. SDK parsers and registry authentication
are excluded from this inventory and remain environment obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12

def ResultEncodingGoal18 : Prop :=
  ∀ result : TerminalResult18,
    aspis_statement.pool_v1.pair_forest_terminal.validate_result result = .ok (.Ok ()) →
    ∃ bytes : Array U8 792#usize,
      aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok bytes)

def AuthenticatedLaneEncodingGoal18 : Prop :=
  ∀ lane : Lane12,
    NonzeroBytes18 lane.master → lane.lane_id.val < 8 → lane.tree.next_leaf_index.val ≤ 1048576 →
    CanonicalWords11 lane.tree.root → CanonicalNodes12 lane.tree.frontier →
    ∃ bytes : Array U8 768#usize,
      pair_forest.encode_lane_from_authenticated_result_v1 lane = .ok (.Ok bytes)

/-- Reused pinned-source inverse; this does not manufacture encoder success. -/
theorem request_roundtrip_on_image18
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (request : Request18) (bytes : Array U8 320#usize)
    (encoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request =
      .ok (.Ok bytes)) :
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      (Array.to_slice bytes) = .ok (.Ok request) := request_codec_roundtrip row request bytes encoded

#print axioms ResultEncodingGoal18
#print axioms AuthenticatedLaneEncodingGoal18
#print axioms request_roundtrip_on_image18
end AspisRefine.BorrowFix18
end
```

## docs/research/future-version/lean/refine/AspisWithdrawLayer1Statement18.lean

Source SHA256: `b391efff0f82993a2df1d5650862ee36516fe9004cf4ca18293ebc3378d0f312`.

- 19: `Entry18`
- 21: `Token18`
- 23: `Settlement18`
- 25: `Registry18`
- 27: `VerifierCheckpoint18`
- 29: `VerifierInfos18`
- 31: `VerifierInstruction18`
- 38: `Layout18`
- 42: `AuthoritySeeds18`
- 45: `SignedSeeds18`
- 47: `VaultSeeds18`
- 53: `SourceSites18`
- 78: `Body18`
- 87: `AtSuccessfulSites18`
- 118: `WithdrawAntecedent18`
- 147: `WithdrawLayer1Statement18`
- 176: `Statement18`

```lean
import AspisDepositLayer1Statement17m
import AspisDepositLayer2Plug11
import contracts.RuntimeCpi_readonlyAccountsAt18

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


/-- SamePage withdrawal with the split verifier checkpoint installed in X21. -/
def Entry18 (a : Fin 17 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from (List.ofFn a) (by simp; scalar_tac)
def Token18 (a : Fin 17 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 11,a 12,a 13,a 14,a 15] (by scalar_tac)
def Settlement18 (a : Fin 17 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 12,a 11,a 13,a 14,a 15] (by scalar_tac)
def Registry18 (a : Fin 17 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 7,a 8] (by scalar_tac)
def VerifierCheckpoint18 (a : Fin 17 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 16] (by scalar_tac)
def VerifierInfos18 (a : Fin 17 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 10,a 0,a 1,a 2,a 7,a 8,a 16,a 9] (by scalar_tac)
def VerifierInstruction18 (a : Fin 17 → solana_account_info.AccountInfo)
    (p : pair_forest_dispatch.PlannedPairForestDispatchV1) : solana_instruction.Instruction :=
  {program_id := p.selected_verifier, data := p.request_bytes,
   accounts := ⟨Slice.from [⟨(a 10).key,false,false⟩,⟨(a 0).key,false,false⟩,
     ⟨(a 1).key,false,false⟩,⟨(a 2).key,false,false⟩,⟨(a 7).key,false,false⟩,
     ⟨(a 8).key,false,false⟩,⟨(a 16).key,false,false⟩] (by scalar_tac)⟩}

def Layout18 (header : history.RootPageHeaderV1) : pair_forest.PairForestSpendLayoutV1 :=
  ⟨.SamePage header,4#usize,5#usize,6#usize,7#usize,9#usize,10#usize,some (16#usize),11#usize⟩

/-- These are the actual ordered invoke_signed seeds, including its bump. -/
def AuthoritySeeds18 (masterBytes : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Slice.from [vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice masterBytes,
    Array.to_slice (Array.make 1#usize [bump])] (by scalar_tac)
def SignedSeeds18 (masterBytes : Array U8 32#usize) (bump : U8) : Slice (Slice (Slice U8)) :=
  Slice.from [AuthoritySeeds18 masterBytes bump] (by scalar_tac)
def VaultSeeds18 (masterBytes : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Slice.from [vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,Array.to_slice masterBytes,
    Array.to_slice (Array.make 1#usize [bump])] (by scalar_tac)

/-- Stage snapshots guard the source/runtime identification, as in SourceSites10.
None is a hypothesis asserting that a stage succeeds. -/
def SourceSites18 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) : Prop :=
  pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs) ∧
  pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
    .ok (.Ok (Layout18 header,marker,some plan,none),runtime) ∧
  marker.preparation = .PopulateProgramOwnedZeroed ∧
  pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
    inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a)
    inputs.request slot = .ok (.Ok dispatch) ∧
  pair_forest.verify_terminal_v1
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
    pool (Entry18 a) inputs (Layout18 header) slot () = .ok (.Ok verified,()) ∧
  pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize (some plan) =
    .ok (.Ok (),runtimeOut) ∧
  history.root_page_append_one_v1 header verified.authenticated.value.verified_afterstate.next_root = .ok append

/-- Four direct writes follow the readonly verifier and the one Token call.
The selected verifier invocation has no descendant CPI; Token is summarized. -/
def Body18 (verifyIx tokenIx : solana_instruction.Instruction)
    (a : Fin 17 → solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (b v c w1 w2 w3 w4 : PhysicalAccountState) (tokenBody : Execution21) : Execution21 :=
  .seq (.call verifyIx (VerifierInfos18 a) [] b v true (.atom b v))
    (.seq (.call tokenIx (Settlement18 a) signers v c true tokenBody)
      (.seq (.atom c w1) (.seq (.atom w1 w2) (.seq (.atom w2 w3) (.atom w3 w4)))))

/-- Once-only adopted occurrence rows on the actual identified nodes.
No physical clause or numerical guard is contained in this identification. -/
def AtSuccessfulSites18 (pool token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (root : Execution21) : Prop :=
  ∀ inputs header marker plan verified dispatch append,
  SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append →
  ∃ (b v c w1 w2 w3 w4 : PhysicalAccountState) (tokenBody : Execution21)
    (entryIx : solana_instruction.Instruction) (masterBytes : Array U8 32#usize),
    entryIx.program_id = pool ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    root = .call entryIx (Entry18 a) [] b w4 true
      (Body18 (VerifierInstruction18 a dispatch) plan.instruction a [(a 14).key]
        b v c w1 w2 w3 w4 tokenBody) ∧
    (let verifier := Execution21.call (VerifierInstruction18 a dispatch) (VerifierInfos18 a)
        [] b v true (.atom b v)
     AspisContracts.RuntimeCpi.readonlyAccountsAt18 [verifier] 0
       (VerifierInstruction18 a dispatch) (VerifierInfos18 a) verifier) ∧
    (let child := Execution21.call plan.instruction (Settlement18 a) [(a 14).key] v c true tokenBody
     AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 plan.instruction (Settlement18 a) child ∧
     AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
       (fun _ ix infos seeds i j => account_write.invoke_signed_copy_two_v1 ix infos seeds i j)
       [child] 0 plan.instruction (Settlement18 a) (SignedSeeds18 masterBytes plan.authority_bump)
       0#usize 2#usize child ∧
     AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0 plan.instruction (Settlement18 a) child) ∧
    WriteAt10 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) c w1 ∧
    WriteAt10 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 w2 ∧
    WriteAt10 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 w3 ∧
    WriteAt10 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3 w4

/-- Branch, entry, runtime and source-success antecedent. The wire's tag 2
selects Withdrawal; its four trailing bump hints are consumed by the source. -/
def WithdrawAntecedent18 (pool token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat) : Prop :=
  Fixed10 ∧ entryIx.data.slice = data ∧ data.val[5]? = some (2#u8) ∧
  pool ≠ token ∧ (a 9).key ≠ pool ∧ (a 9).key ≠ token ∧
  Function.Injective (fun i => (a i).key) ∧
  (a 2).owner = pool ∧ (a 3).owner = pool ∧ (a 4).owner = pool ∧
  SamePageEntry10 root.pre (a 2).key n ∧
  (root.pre (a 4).key).copied_data.deref.val = List.replicate 208 (0#u8) ∧
  NonNative3 token (root.pre (a 12).key) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (Entry18 a) root ∧
  AspisContracts.EntryLamports lamports (Entry18 a) root ∧
  AspisContracts.EntryOwner (Entry18 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry18 a) ∧
  AtSuccessfulSites18 pool token a data slot rent runtime runtimeOut root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry18 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
    [root] 0 entryIx (Entry18 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime =
    .ok (.Ok (),runtimeOut)

/-- Statement only. Clause proofs belong to the next round. -/
def WithdrawLayer1Statement18 : Prop :=
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n →
  LocalPhysical10 pool token (a 12).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (masterBytes : Array U8 32#usize),
    SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
    inputs.request.public = .Withdrawal pub ∧
    plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
    plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧
    plan.amount.val = pub.amount.val ∧ 0 < plan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 12).key (a 13).key plan.amount.val) ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key)

abbrev Statement18 := WithdrawLayer1Statement18

#print axioms WithdrawLayer1Statement18
end AspisRefine.BorrowFix18
end
```

## docs/research/future-version/lean/refine/AspisWithdrawLayer2Plug18.lean

Source SHA256: `93f684548621b3f7a19fb6678f6f2e0746281cc2b20623c42b4b11d62aecde7d`.

- 22: `physical_single18`
- 66: `initial_width18`
- 82: `deposit_layer2_plug17m`
- 110: `withdraw_layer2_plug18`

```lean
import AspisWithdrawLayer1Statement18
import AspisVaultPhysicalProof7

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


open AspisRefine.BorrowFix11 AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix18m

/-- Transaction assembly from one successful-root refinement. -/
theorem physical_single18 (pool token key system : solana_pubkey.Pubkey)
    (root : Execution21) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (nonnative : NonNative3 token (root.pre key))
    (localPhysical : LocalPhysical10 pool token key root) (allSuccess : AllCallsSucceeded root)
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1)) :
    PhysicalTransaction pool token key t rss := by
  have rootList : t.1.instructions = [root] := rootEnumeration.trans soleRoot
  have entryLink : root.pre = t.1.entry := by
    rw [rootList] at threading
    cases threading with | cons _ _ _ _ h _ => exact h
  have rootMember (r) (hr : r ∈ t.2) : r.1 = root := by
    have hm : r.1 ∈ t.2.map Prod.fst := List.mem_map.mpr ⟨r,hr,rfl⟩
    simpa only [soleRoot,List.mem_singleton] using hm
  have entryToken : (t.1.entry key).copied_owner = token := by
    rw [← entryLink]
    exact nonnative.1
  have preprocessingData : (t.1.entry key).copied_data =
      (t.1.before key).copied_data := by
    obtain ⟨owner,frame | nonce⟩ := preprocess.2 key
    · exact frame
    · exact False.elim (systemDifferent (nonce.symm.trans (owner.symm.trans entryToken)))
  have physical : PhysicalTransaction pool token key t rss := by
    refine ⟨⟨preprocessingData,?_⟩,?_,?_⟩
    · rw [committed]
      refine ⟨rootEnumeration,threading,receiptAssembly,?_⟩
      intro r hr
      rw [rootMember r hr]
      exact localPhysical
    · intro failed
      rw [committed] at failed
      cases failed
    · intro _ e he
      rw [rootList] at he
      have eq : e = root := List.mem_singleton.mp he
      simpa only [eq] using allSuccess
  exact physical

/-- Initial width follows from preprocessing and the entry Token domain. -/
theorem initial_width18 (pool token key : solana_pubkey.Pubkey) (root : Execution21)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (nonnative : NonNative3 token (root.pre key))
    (physical : PhysicalTransaction pool token key t rss)
    (rootList : t.1.instructions = [root]) (committed : t.1.committed = true) :
    (t.1.before key).copied_data.deref.val.length = 165 := by
  have thread := physical.1.2
  rw [committed] at thread
  have threading := thread.2.1
  rw [rootList] at threading
  have entry : root.pre = t.1.entry := by
    cases threading with | cons _ _ _ _ h _ => exact h
  rw [← physical.1.1,← entry]
  exact nonnative.2.1

/-- Statement17m is consumed as a hypothesis, retaining all transaction facts. -/
theorem deposit_layer2_plug17m (layer1 : Statement17m)
    (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n)
    (frame : TokenFrame17m root)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1) :
    PhysicalTransaction pool token (a 6).key t rss ∧
    SolvencyConclusion4 pool token (a 6).key [rss] t.1.before t.1.after := by
  have localResult := layer1 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n h frame
  rcases h with ⟨_,_,_,_,_,_,_,nonnative,_,_,_,_,_,_,_,_,_,_,_,_,_,allSuccess,_⟩
  have physical := physical_single18 pool token (a 6).key system root t rss nonnative localResult.1 allSuccess
    systemDifferent preprocess committed rootEnumeration soleRoot threading receiptAssembly
  have width := initial_width18 pool token (a 6).key root t rss nonnative physical
    (rootEnumeration.trans soleRoot) committed
  exact ⟨physical,layer2_proved7 pool token (a 6).key (t.1.before (a 6).key)
    [t] [rss] t.1.before t.1.after width rfl ⟨rfl,rfl⟩ (.cons physical .nil)⟩

/-- The unproved withdrawal statement suffices for the unchanged Layer 2. -/
theorem withdraw_layer2_plug18 (layer1 : Statement18)
    (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1) :
    PhysicalTransaction pool token (a 12).key t rss ∧
    SolvencyConclusion4 pool token (a 12).key [rss] t.1.before t.1.after := by
  have result := layer1 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,nonnative,_,_,_,_,_,_,_,_,_,_,_,_,_,allSuccess,_⟩
  have physical := physical_single18 pool token (a 12).key system root t rss nonnative result.1 allSuccess
    systemDifferent preprocess committed rootEnumeration soleRoot threading receiptAssembly
  have width := initial_width18 pool token (a 12).key root t rss nonnative physical
    (rootEnumeration.trans soleRoot) committed
  exact ⟨physical,layer2_proved7 pool token (a 12).key (t.1.before (a 12).key)
    [t] [rss] t.1.before t.1.after width rfl ⟨rfl,rfl⟩ (.cons physical .nil)⟩

#print axioms physical_single18
#print axioms initial_width18
#print axioms deposit_layer2_plug17m
#print axioms withdraw_layer2_plug18
end AspisRefine.BorrowFix18
end
```

## docs/research/future-version/lean/refine/AspisWithdrawSequencePlug18.lean

Source SHA256: `a53a96d7e397b6694c24f8ebaef4306bf71531dad10aeed61ebe71d62fb5be34`.

- 23: `deposit_then_withdraw_layer2_plug18`
- 78: `withdraw_debit_positive18`

```lean
import AspisWithdrawLayer2Plug18

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


open AspisRefine.BorrowFix11 AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix18m


/-- Two complete invocation instances, with fresh per-entry cells permitted.
Only the selected vault key and physical transaction endpoints are shared. -/
theorem deposit_then_withdraw_layer2_plug18
    (deposit : Statement17m) (withdraw : Statement18)
    (pool token : solana_pubkey.Pubkey) (aD : Fin 8 → solana_account_info.AccountInfo)
    (dataD : Slice U8) (rentD : solana_rent.Rent) (runtimeD runtimeOutD : processor.SolanaPoolCpiRuntimeV1)
    (cellsD : PoolCellBytes) (lamportsD : PoolCellLamports) (rootD : Execution21)
    (entryIxD : solana_instruction.Instruction) (depthD topD : Usize) (nD : Nat)
    (hD : Antecedent16 pool token aD dataD rentD runtimeD runtimeOutD cellsD lamportsD rootD entryIxD depthD topD nD)
    (frameD : TokenFrame17m rootD)
    (systemD : solana_pubkey.Pubkey) (tD : ObservedTransaction13) (rssD : List (List Receipt1))
    (systemDifferentD : systemD ≠ token)
    (preprocessD : AspisContracts.RUNTIME_CUSTODY21.preprocess13 systemD tD.1)
    (committedD : tD.1.committed = true)
    (rootEnumerationD : tD.1.instructions = tD.2.map Prod.fst)
    (soleRootD : tD.2.map Prod.fst = [rootD])
    (threadingD : Thread21 tD.1.instructions tD.1.entry tD.1.tentative)
    (receiptAssemblyD : rssD = tD.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPoolD : PoolCalls11 pool rootD = 1)
    (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1)
    (sameVault : (aD 6).key = (a 12).key) (successor : t.1.before = tD.1.after) :
    PhysicalTransaction pool token (a 12).key tD rssD ∧
    PhysicalTransaction pool token (a 12).key t rss ∧
    SolvencyConclusion4 pool token (a 12).key [rssD,rss] tD.1.before t.1.after := by
  have pd := (deposit_layer2_plug17m deposit pool token aD dataD rentD runtimeD runtimeOutD
    cellsD lamportsD rootD entryIxD depthD topD nD hD frameD systemD tD rssD
    systemDifferentD preprocessD committedD rootEnumerationD soleRootD threadingD receiptAssemblyD onlyPoolD).1
  rw [sameVault] at pd
  have pw := (withdraw_layer2_plug18 withdraw pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h system t rss systemDifferent preprocess committed
    rootEnumeration soleRoot threading receiptAssembly onlyPool).1
  have nonnative := hD.2.2.2.2.2.2.2.1
  have width := initial_width18 pool token (aD 6).key rootD tD rssD nonnative
    ((deposit_layer2_plug17m deposit pool token aD dataD rentD runtimeD runtimeOutD
      cellsD lamportsD rootD entryIxD depthD topD nD hD frameD systemD tD rssD
      systemDifferentD preprocessD committedD rootEnumerationD soleRootD threadingD receiptAssemblyD onlyPoolD).1)
    (rootEnumerationD.trans soleRootD) committedD
  rw [sameVault] at width
  exact ⟨pd,pw,layer2_proved7 pool token (a 12).key (tD.1.before (a 12).key)
    [tD,t] [rssD,rss] tD.1.before t.1.after width rfl
    ⟨rfl,successor,rfl⟩ (.cons pd (.cons pw .nil))⟩

/-- Explicit debit observation from Statement18 and exact root/receipt assembly. -/
theorem withdraw_debit_positive18 (layer1 : Statement18)
    (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (soleRoot : t.2.map Prod.fst = [root])
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1)) :
    ∃ amount : Nat, 0 < amount ∧ debits16 pool token (a 12).key rss.flatten = amount := by
  obtain ⟨_,_,i,hdr,m,p,v,d,app,pub,bytes,source,payment,program,vault,mint,dest,authority,
    amount,positive,built,decoded,receipts,rest⟩ :=
      layer1 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h
  have assembled : rss = [scopedReceipts16 token [] root] := by
    rw [receiptAssembly]
    have eq := congrArg (List.map (scopedReceipts16 token [])) soleRoot
    simpa only [List.map_map,Function.comp_def,List.map_cons,List.map_nil] using eq
  have unique := h.2.2.2.2.2.2.1
  have different : (a 12).key ≠ (a 13).key := by
    intro eq
    have bad := congrArg Fin.val (unique eq)
    norm_num at bad
  refine ⟨p.amount.val,positive,?_⟩
  rw [assembled,receipts]
  simp [debits16,contribution4,decodedFlow4,program,decoded,different]

#print axioms deposit_then_withdraw_layer2_plug18
#print axioms withdraw_debit_positive18
end AspisRefine.BorrowFix18
end
```

## docs/research/future-version/lean/refine/AspisWithdrawVacuityFrontier18.lean

Source SHA256: `a47840f3b168cb0291f9ead98c67ccca5bf8c271addd0b765f16c36680acb694`.

- 30: `Cells18`
- 33: `cells_at18`
- 41: `finite_read_tables18`
- 60: `withdraw_load_requires_checkpoint18`
- 71: `checkpoint_requires_read18`
- 89: `handler_from_stages18`

```lean
import AspisWithdrawComputationCorrection18
import AspisDepositObsConsistent14

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


open AspisRefine.BorrowFix11 AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix18m



open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix15


open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14

/-- A finite read table, deliberately independent of any SDK-success Obs.
It covers every role and permits repeated indices with identical results. -/
def Cells18 (a : Fin 17 → solana_account_info.AccountInfo) (images : Fin 17 → Slice U8) : PoolCellBytes :=
  fun cell => if h : ∃ i, (a i).data = cell then images (Classical.choose h) else Slice.from [] (by simp)

theorem cells_at18 (a : Fin 17 → solana_account_info.AccountInfo) (images : Fin 17 → Slice U8)
    (distinct : Function.Injective (fun i => (a i).data)) (i : Fin 17) :
    Cells18 a images (a i).data = images i := by
  unfold Cells18
  split
  next h => rw [distinct (Classical.choose_spec h)]
  next h => exact False.elim (h ⟨i,rfl⟩)

theorem finite_read_tables18 (a : Fin 17 → solana_account_info.AccountInfo)
    (images : Fin 17 → Slice U8) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (sites : List (Fin 17))
    (keys : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data)) :
    Functional13 (Assignments14 sites a (fun i => Result.ok
      ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
    Functional13 (Assignments14 sites g (fun i => Result.ok (images i))) ∧
    Functional13 (Assignments14 sites (fun i => (a i).data) images) ∧
    Functional13 (Assignments14 sites a (fun i => Result.ok (a i,back i))) ∧
    (∀ i, Cells18 a images (a i).data = images i) := by
  have infos : Function.Injective a := fun _ _ h => keys (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,assignments_functional14 _ _ _ infos,
    cells_at18 a images handles⟩

/-- Positive load necessarily reaches the retained-checkpoint SDK boundary.
This does not assume that boundary succeeds in a constructed execution. -/
theorem withdraw_load_requires_checkpoint18 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs)) :
    ∃ c : Checkpoint18, CheckpointBoundary18 pool a c := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at1 : Slice.index_usize (Entry18 a) 1#usize = .ok (a 1) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.load_terminal_inputs_v1 at success
  simp only [at0,at1,bind_ok] at success
  accepted_steps success
  all_goals exact ⟨_,by assumption⟩

theorem checkpoint_requires_read18 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (c : Checkpoint18)
    (success : CheckpointBoundary18 pool a c) :
    ∃ (g : Guard14) (r : Release14) (bytes : Slice U8),
      solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok g,r) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok bytes := by
  unfold CheckpointBoundary18 pair_forest.decode_terminal_checkpoint_box_v1 at success
  have inner : ∃ value, pair_forest.decode_retained_pair_forest_checkpoint_account_v1 pool (a 0).key (a 1) =
      .ok (.Ok value) := by
    accepted_steps success
    all_goals exact ⟨_,by assumption⟩
  obtain ⟨value,observed⟩ := inner
  unfold pair_forest.decode_retained_pair_forest_checkpoint_account_v1 at observed
  accepted_steps observed
  all_goals exact ⟨_,_,_,by assumption,by assumption⟩

/-- Sufficient stage list for the exact missing handler-success equation.
These are local precursor hypotheses, not an adopted contract or satisfier. -/
theorem handler_from_stages18
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (load : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs))
    (prepare : pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (Layout18 header,marker,some plan,none),runtime))
    (verify : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry18 a) inputs (Layout18 header) slot () = .ok (.Ok verified,()))
    (settle : pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize (some plan) =
      .ok (.Ok (),runtimeOut))
    (writes : pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified
      marker.encoded_marker none = .ok (.Ok ()))
    (returned : solana_program.program.set_return_data (Array.to_slice verified.result_bytes) = .ok ()) :
    pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime =
      .ok (.Ok (),runtimeOut) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  simp only [pair_forest.process_pair_forest_terminal_v1,pair_forest.process_pair_forest_terminal_with_host_v1,
    load,prepare,verify,at0,settle,nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker,
    writes,lift,bind_ok,uncurry_apply_pair]
  simp only [pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1,
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data,
    returned,bind_ok]
  simp only [show (Layout18 header).token_start = 11#usize from rfl,settle,bind_ok,uncurry_apply_pair]


#print axioms cells_at18
#print axioms finite_read_tables18
#print axioms withdraw_load_requires_checkpoint18
#print axioms checkpoint_requires_read18
#print axioms handler_from_stages18
end AspisRefine.BorrowFix18
end
```

## docs/research/future-version/lean/refine/contracts/CoreOptionResultCombinators_poolOptionU64Eq18.lean

Source SHA256: `d901f189f618892f30f2085c214a7532455e934227e30ffb6445d251c1d4d91f`.

- 8: `_root_.AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18`

```lean
import AspisX2.Funs

/-! CoreOptionResultCombinators HM-C, Option equality at U64. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18 : Prop :=
  ∀ x y : Option U64,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 x y =
      .ok (decide (x = y))
end AspisX2
```

## docs/research/future-version/lean/refine/contracts/RuntimeCpi_readonlyAccountsAt18.lean

Source SHA256: `893c8bd09125b9aaebde382c026f0fbb5d771a1b4fcc287798e2397ccdc69c5b`.

- 8: `_root_.AspisContracts.RuntimeCpi.readonlyAccountsAt18`

```lean
import contracts.RuntimeCpi_unpassedAccountsAt18

/-! RuntimeCpi R:131: no writable instruction meta permits a physical change. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1

def _root_.AspisContracts.RuntimeCpi.readonlyAccountsAt18
    (calls : List Execution21) (n : Nat) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root →
  ∀ key, (∀ m ∈ ix.accounts.val, m.pubkey = key → m.is_writable = false) →
    root.post key = root.pre key
end AspisX2
```

## docs/research/future-version/lean/refine/contracts/RuntimeCpi_unpassedAccountsAt18.lean

Source SHA256: `8e958c2971ca3e820d9401b395711eb62d55fd89087a45fb203888de9a3ede0c`.

- 9: `_root_.AspisContracts.RuntimeCpi.unpassedAccountsAt18`

```lean
import contracts.RuntimeCpi_copyOccurrence1

/-! RuntimeCpi R:131, unpassed-account projection at one reached CPI.
The state is selected by the occurrence, never universally varied. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1

def _root_.AspisContracts.RuntimeCpi.unpassedAccountsAt18
    (calls : List Execution21) (n : Nat) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root →
  ∀ key, (∀ m ∈ ix.accounts.val, m.pubkey ≠ key) → root.post key = root.pre key

end AspisX2
```

