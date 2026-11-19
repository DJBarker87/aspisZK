# Round 17 exact sources and statements

All new theorem binders, definitions, namespace opens and proofs are reproduced below.

## docs/research/future-version/lean/refine/AspisDepositAdmission17.lean

Source SHA256: `d7258d5844812cd52f53a9ff01804f17271630a18d586b9872106d0d92a27a59`.

- 16: `write_preserves_length17`
- 35: `write_physical_admission17`

```lean
import AspisDepositSourceBounds17

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- In-range overwrite with exactly matching payload preserves data length. -/
theorem write_preserves_length17 (info : solana_account_info.AccountInfo)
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
theorem write_physical_admission17
    (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n)
    (frame : TokenFrame17 root) : WritePhysicalAdmission16 pool a data root := by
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
  have unchanged := token_frame_at17 _ _ a signers b c w1 w2 w3 body frame
  obtain ⟨laneUnpassed,pageUnpassed⟩ := lane_page_unpassed17 a unique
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
  have rootLength := write_preserves_length17 _ _ _ _ _ _ rootBounds wr rootWrite
  have filledBounds : WriteBounds16 (a 2) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 := by
    refine ⟨fo,fs,?_⟩
    rw [rootLength,firstFrame,pageFrame,← pageLength]
    exact ff
  exact ⟨laneBounds,rootBounds,filledBounds⟩

#print axioms write_preserves_length17
#print axioms write_physical_admission17
end AspisRefine.BorrowFix17
end
```

## docs/research/future-version/lean/refine/AspisDepositCpiFrame17.lean

Source SHA256: `5f68d224bedf6e53a9487d89f3a0d03f2bcc2cf7d947a0f5eee484af98c7d93d`.

- 19: `TokenFrame17`
- 26: `token_frame_at17`
- 38: `lane_page_unpassed17`

```lean
import contracts.RuntimeCpi_unpassedAccountsAt17
import AspisDepositWriteBounds16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- One application of RuntimeCpi at the first CPI of this execution.
Antecedent16 identifies this node as the one Token settlement call.
No alternative pre/post states are quantified by this hypothesis. -/
def TokenFrame17 (root : Execution21) : Prop :=
  match root with
  | .call _ _ _ _ _ _ (.seq (.call ix infos signers b c true body) _) =>
    let child := Execution21.call ix infos signers b c true body
    AspisContracts.RuntimeCpi.unpassedAccountsAt17 [child] 0 ix infos child
  | _ => True

theorem token_frame_at17
    (ix entryIx : solana_instruction.Instruction) (a : Fin 8 → solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b c w1 w2 w3 : PhysicalAccountState)
    (body : Execution21)
    (frame : TokenFrame17 (.call entryIx (EntrySlice10 a) [] b w3 true
      (Body10 ix (SettlementSlice10 a) signers b c w1 w2 w3 body))) :
    ∀ key, (∀ info ∈ (SettlementSlice10 a).val, info.key ≠ key) → c key = b key := by
  have reached : ReachedCall [Execution21.call ix (SettlementSlice10 a) signers b c true body]
      0 ix (SettlementSlice10 a) (.call ix (SettlementSlice10 a) signers b c true body) :=
    ⟨rfl,signers,b,c,body,rfl⟩
  exact frame reached

theorem lane_page_unpassed17 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) :
    (∀ info ∈ (SettlementSlice10 a).val, info.key ≠ (a 1).key) ∧
    (∀ info ∈ (SettlementSlice10 a).val, info.key ≠ (a 2).key) := by
  constructor <;> intro info member <;>
    simp only [SettlementSlice10,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad

#print axioms token_frame_at17
#print axioms lane_page_unpassed17
end AspisRefine.BorrowFix17
end
```

## docs/research/future-version/lean/refine/AspisDepositLayer1Statement17.lean

Source SHA256: `ed84ae3af53edfe862deb5da46dc836005c3a8587a36d5e00641355c9a7cf3e5`.

- 18: `Statement17`
- 38: `deposit_layer1_17`

```lean
import AspisDepositAdmission17
import AspisDepositLayer1Statement16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Original whole conclusion, with the adopted occurrence frame replacing
the round-16 unproved write-admission premise. -/
def Statement17 : Prop :=
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n →
  TokenFrame17 root →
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

theorem deposit_layer1_17 : Statement17 := by
  intro pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n h frame
  exact deposit_layer1_16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n
    h (write_physical_admission17 h frame)

#print axioms deposit_layer1_17
end AspisRefine.BorrowFix17
end
```

## docs/research/future-version/lean/refine/AspisDepositLayer2Plug17.lean

Source SHA256: `8e1f49cd8f15740b5dd9e49ac039ec036c3610db62ad79268de38d5846b5f5f1`.

- 20: `deposit_layer2_plug17`

```lean
import AspisDepositLayer1Statement17
import AspisDepositLayer2Plug16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix16Plug

/-- The round-11 consumer, through the corrected round-16 plug, with
physical write admission derived from the adopted occurrence frame. -/
theorem deposit_layer2_plug17
    (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n)
    (frame : TokenFrame17 root)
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
  have admission := write_physical_admission17 h frame
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  exact deposit_layer2_plug16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n
    fixed dataEq different unique laneOwner pageOwner samePage nonnative carried
    entryData entryLamports entryOwner clones metadata sites tokenId reached height topSdk
    accepted topOne allSuccess handler admission system t rss systemDifferent preprocess committed
    rootEnumeration soleRoot threading receiptAssembly onlyPool

#print axioms deposit_layer2_plug17
end AspisRefine.BorrowFix17
end
```

## docs/research/future-version/lean/refine/AspisDepositRelativeWitness17.lean

Source SHA256: `6c1e51e5679524efb916fefee88a025ef1d78a7fb628ee034e666c2d90c941fb`.

- 22: `relative_whole_and_consistent17`

```lean
import AspisDepositRelativeWitness15
import AspisDepositWitnessCounter16
import AspisDepositWitnessFrame17
import AspisDepositLayer1Statement17

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.BorrowFix15

/-- The same independently checked relative execution now satisfies the
entire Statement17 antecedent; no extra SDK observation is assumed. -/
theorem relative_whole_and_consistent17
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
       (EntryInstruction10 pool a) 1#usize 1#usize 1 ∧ TokenFrame17 root) := by
  dsimp only
  obtain ⟨zero,bytes,masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,consistent,atCells,returned,whole⟩ :=
    relative_whole_and_consistent15 pool token loader vaultAuthority raw
      deployment registry authority binding masterBump laneBump pageBump vaultBump authorityBump
      base rest rent runtime lamports g r back fixed keyReturnTotality14 programsDifferent unique
      tokenKey nonzeroKeys dataHandlesDistinct14 refGuardsDistinct14 nonzeroBindings chunks
  refine ⟨zero,bytes,masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,consistent,atCells,returned,?_⟩
  intro carried cloneRow obs
  obtain ⟨handler,hyp⟩ := whole carried cloneRow obs
  exact ⟨handler,hyp,witness_antecedent16 pool token _ _ _ _ rent runtime runtime handler hyp,
    witness_token_frame17 pool token _ _ _ _ _ _ _ _ _⟩

#print axioms relative_whole_and_consistent17
end AspisRefine.BorrowFix17
end
```

## docs/research/future-version/lean/refine/AspisDepositSourceBounds17.lean

Source SHA256: `2fba31c05fa6d4892ce3b99a17d822bed2d9a86298940ab79dfefdd400191bae`.

- 16: `range_fits17`
- 32: `entry_length17`
- 50: `source_write_bounds17`

```lean
import AspisDepositCpiFrame17

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- A successful range check entails the non-wrapping numeric guards. -/
theorem range_fits17 (len start stop : Usize) (bytes : Slice U8)
    (fits : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true) :
    start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧ stop.val ≤ len.val := by
  unfold pair_forest.write_range_fits_v1 at fits
  split at fits
  · rename_i ordered
    simp only [lift,bind_ok] at fits
    split at fits
    · rename_i sized
      have eq := congrArg UScalar.val sized
      rw [AspisRefine.BorrowFix12.small_sub12 stop start ordered,Slice.len_val] at eq
      exact ⟨ordered,eq,by simpa using fits⟩
    · simp at fits
  · simp at fits

/-- Length read at the emitted helper is linked to this invocation's entry. -/
theorem entry_length17 (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (root : Execution21) (j : Fin 8) (index len : Usize)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (EntrySlice10 a) root)
    (member : Slice.index_usize (EntrySlice10 a) index = .ok (a j))
    (read : pair_forest.account_data_len_v1 (a j) = .ok (.Ok len)) :
    len.val = (root.pre (a j).key).copied_data.deref.val.length := by
  unfold pair_forest.account_data_len_v1 at read
  accepted_steps read
  all_goals
    have same := carried (a j) _ _ _ (by assumption) (by assumption)
    have physical := entry _ _ member
    have equal := core.result.Result.Ok.inj (Result.ok_injective read)
    subst len
    rw [Slice.len_val,same,physical]

/-- Source write success supplies both old lengths and all three fit checks.
Both reads precede the first write in the emitted helper. -/
theorem source_write_bounds17 (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (append : history.RootPageAppendOneV1)
    (appended : history.root_page_append_one_v1 header inputs.append.root = .ok append)
    (success : pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none
      (.ExistingSamePage header) inputs = .ok (.Ok ())) :
    ∃ laneLen pageLen : Usize,
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok pageLen) ∧
      (0#usize).val ≤ (768#usize).val ∧
      (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
      (768#usize).val ≤ laneLen.val ∧
      append.root_start.val ≤ append.root_end.val ∧
      append.root_end.val - append.root_start.val = (Array.to_slice append.root_bytes).val.length ∧
      append.root_end.val ≤ pageLen.val ∧
      append.filled_start.val ≤ append.filled_end.val ∧
      append.filled_end.val - append.filled_start.val = (Array.to_slice append.filled_bytes).val.length ∧
      append.filled_end.val ≤ pageLen.val := by
  have lane : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (EntrySlice10 a) 2#usize = .ok (a 2) := by
    simp [EntrySlice10,Slice.index_usize]
  unfold pair_forest.write_deposit_accounts_v1 pair_forest.deposit_page_write_v1 at success
  simp only [lane,page,appended,bind_ok,uncurry_apply_pair,lift,AspisRefine.BorrowFix12.lane_size12,
    pair_forest.created_or_account_data_len_v1] at success
  accepted_steps success
  all_goals
    rename_i laneLen hl sl pageLen hp sp lf sf pf sw unit hw
    have rootFits := pf
    unfold pair_forest.root_page_write_fits_v1 at rootFits
    simp only [lift,bind_ok] at rootFits
    accepted_steps rootFits
    all_goals
      have laneFit := range_fits17 laneLen (0#usize) (768#usize) (Array.to_slice inputs.next_lane_image) lf
      have rootFit := range_fits17 pageLen append.root_start append.root_end (Array.to_slice append.root_bytes) (by assumption)
      have filledFit := range_fits17 pageLen append.filled_start append.filled_end (Array.to_slice append.filled_bytes) (by assumption)
      exact ⟨laneLen,pageLen,hl,hp,laneFit.1,laneFit.2.1,laneFit.2.2,
        rootFit.1,rootFit.2.1,rootFit.2.2,filledFit⟩

#print axioms range_fits17
#print axioms entry_length17
#print axioms source_write_bounds17
end AspisRefine.BorrowFix17
end
```

## docs/research/future-version/lean/refine/AspisDepositWitnessFrame17.lean

Source SHA256: `83d4c04ab7b894fbabaff9fca7054c0c55b822ce06a6fec50343b171a4b19e0e`.

- 18: `witness_token_frame17`

```lean
import AspisDepositCpiFrame17
import AspisDepositSatisfier10

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The round-15 physical trace already leaves every unpassed account
unchanged at the CPI. This is independent of all SDK success observations. -/
theorem witness_token_frame17 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) :
    TokenFrame17 (WitnessRoot10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot) := by
  intro reached key unpassed
  have sourceDifferent : key ≠ (a 4).key :=
    Ne.symm (unpassed (a 4) (by simp [SettlementSlice10]))
  have vaultDifferent : key ≠ (a 6).key :=
    Ne.symm (unpassed (a 6) (by simp [SettlementSlice10]))
  change CpiAfter10 token a cells lamports base rest sourceHead vaultHead key =
    EntryWorld10 a cells lamports rest key
  simp only [CpiAfter10,CopiesPost10,if_neg sourceDifferent,if_neg vaultDifferent]

#print axioms witness_token_frame17
end AspisRefine.BorrowFix17
end
```

## docs/research/future-version/lean/refine/contracts/RuntimeCpi_unpassedAccountsAt17.lean

Source SHA256: `eddf2a860b4e9107f112f126b527999e82f88209498f0620be316a0c028ba5a0`.

- 9: `_root_.AspisContracts.RuntimeCpi.unpassedAccountsAt17`

```lean
import contracts.RuntimeCpi_copyOccurrence1

/-! RuntimeCpi R:131, unpassed-account projection at one reached CPI.
The state is selected by the occurrence, never universally varied. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1

def _root_.AspisContracts.RuntimeCpi.unpassedAccountsAt17
    (calls : List Execution21) (n : Nat) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root →
  ∀ key, (∀ info ∈ infos.val, info.key ≠ key) → root.post key = root.pre key

end AspisX2
```

## Imported antecedent and observation definitions (unchanged)

### AspisDepositDepth16.lean

Source line 16.

```lean
def Antecedent16
  (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat) : Prop :=
  Fixed10 ∧
  entryIx.data.slice = data ∧
  pool ≠ token ∧ Function.Injective (fun i => (a i).key) ∧
  (a 1).owner = pool ∧ (a 2).owner = pool ∧
  SamePageEntry10 root.pre (a 1).key n ∧
  NonNative3 token (root.pre (a 6).key) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (EntrySlice10 a) root ∧
  AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
  AspisContracts.EntryOwner (EntrySlice10 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (EntrySlice10 a) ∧
  AtSuccessfulSites10 pool token a data root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (EntrySlice10 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt
    (fun _ => processor.runtime_stack_height_v1) [root] 0 entryIx (EntrySlice10 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
  depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (EntrySlice10 a) data rent runtime =
    .ok (.Ok (),runtimeOut)

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}
```

### AspisDepositLayer1Statement10.lean

Source line 39.

```lean
def EntrySlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7] (by scalar_tac)
```

Source line 41.

```lean
def SettlementSlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 4,a 3,a 6,a 5,a 7] (by scalar_tac)
```

Source line 43.

```lean
def TokenSlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 3,a 4,a 5,a 6,a 7] (by scalar_tac)
```

Source line 46.

```lean
def EmptySeeds10 : Slice (Slice (Slice U8)) := Slice.from [] (by scalar_tac)
```

Source line 50.

```lean
def TransferChecked10 (token source mint vault authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) : Result solana_instruction.Instruction := do
  let bytes ← lift (core.num.U64.to_le_bytes amount)
  let data := Slice.from (12#u8 :: (bytes.val ++ [decimals])) (by
    have width := bytes.length_eq
    simp only [List.length_cons,List.length_append,List.length_nil] at *
    scalar_tac)
  .ok { program_id := token
        accounts := ⟨Array.to_slice (Array.make 4#usize
          [⟨source,false,true⟩,⟨mint,false,false⟩,⟨vault,false,true⟩,⟨authority,true,false⟩])⟩
        data := ⟨data⟩ }
```

Source line 64.

```lean
def WriteAt10 (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before after : PhysicalAccountState) : Prop :=
  start.val ≤ stop.val → stop.val - start.val = bytes.val.length →
  stop.val ≤ (before a.key).copied_data.deref.val.length →
  account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) →
  (after a.key).copied_owner = (before a.key).copied_owner ∧
  (after a.key).copied_lamports = (before a.key).copied_lamports ∧
  (after a.key).copied_data.deref.val =
    (before a.key).copied_data.deref.val.take start.val ++ bytes.val ++
      (before a.key).copied_data.deref.val.drop stop.val ∧
  ∀ key, key ≠ a.key → after key = before key
```

Source line 78.

```lean
def ReadMetadata10 (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (accounts : Slice solana_account_info.AccountInfo) : Prop :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    (∀ n, solana_account_info.AccountInfo.data_len a = .ok n → n.val = (cells a.data).val.length) ∧
    (∀ b, solana_account_info.AccountInfo.data_is_empty a = .ok b →
      b = decide ((cells a.data).val = [])) ∧
    (∀ n, solana_account_info.AccountInfo.impl.lamports a = .ok n → n = lamports a.lamports)
```

Source line 88.

```lean
def Fixed10 : Prop :=
  AspisContracts.SdkTypeModels.poolPubkeyEq ∧
  AspisContracts.SdkTypeModels.poolPubkeyBytes ∧
  AspisContracts.SdkInstructionBuilders.poolAccountMeta ∧
  AspisContracts.CoreArraySliceOps.poolSliceArrayEq ∧
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe ∧
  AspisContracts.CoreOptionResultCombinators.poolIsOkAnd ∧
  AspisContracts.CoreOptionResultCombinators.poolResultOk ∧
  AspisContracts.CoreOptionResultCombinators.poolDeposit10 ∧
  AspisContracts.SdkTypeModels.poolAsRef10 ∧
  AspisContracts.SdkAddressDerivation.poolFind10 ∧
  AspisContracts.CoreSliceIteratorModel.poolChunks10
```

Source line 104.

```lean
def SamePageEntry10 (before : PhysicalAccountState) (lane : solana_pubkey.Pubkey)
    (n : Nat) : Prop :=
  (before lane).copied_data.deref.val.length = 768 ∧
  littleEndian1 (((before lane).copied_data.deref.val.drop 88).take 8) = n ∧
  0 < n ∧ n + 1 < 2^64 ∧ n / 256 = (n+1) / 256
```

Source line 112.

```lean
def Body10 (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b c w1 w2 w3 : PhysicalAccountState)
    (tokenBody : Execution21) : Execution21 :=
  .seq (.call ix infos signers b c true tokenBody)
    (.seq (.atom c w1) (.seq (.atom w1 w2) (.atom w2 w3)))
```

Source line 121.

```lean
def LocalPhysical10 (pool token key : solana_pubkey.Pubkey) (root : Execution21) : Prop :=
  root.RootSuccess ∧ Endpoints4 pool token [] root ∧
  Frames4 pool token key [] root ∧ Nested4 pool token [] root ∧
  TokenEffects4 pool token key [] root ∧ Scope4 pool token key [] root
```

Source line 129.

```lean
def SourceSites10 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.DepositInputsV1)
    (header : history.RootPageHeaderV1) (plan : vault.LegacyDepositTransferPlanV1)
    (append : history.RootPageAppendOneV1) : Prop :=
  pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs) ∧
  pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
    inputs.lane inputs.append.root_sequence = .ok (.Ok (.ExistingSamePage header,3#usize,8#usize)) ∧
  pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize = .ok (.Ok plan) ∧
  history.root_page_append_one_v1 header inputs.append.root = .ok append
```

Source line 145.

```lean
def AtSuccessfulSites10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (data : Slice U8)
    (root : Execution21) : Prop :=
  ∀ inputs header plan append, SourceSites10 pool a data inputs header plan append →
  ∃ (b c w1 w2 w3 : PhysicalAccountState) (tokenBody : Execution21)
      (signers : List solana_pubkey.Pubkey) (entryIx : solana_instruction.Instruction),
    entryIx.program_id = pool ∧
    root = .call entryIx (EntrySlice10 a) [] b w3 true
      (Body10 plan.instruction (SettlementSlice10 a) signers b c w1 w2 w3 tokenBody) ∧
    (let child := Execution21.call plan.instruction (SettlementSlice10 a) signers b c true tokenBody
     let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
       account_write.invoke_copy_two_v1 ix infos first second
     AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
       plan.instruction (SettlementSlice10 a) EmptySeeds10 0#usize 2#usize child ∧
     AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
       plan.instruction (SettlementSlice10 a) child) ∧
    WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
    WriteAt10 (a 2) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 w2 ∧
    WriteAt10 (a 2) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 w3
```

Source line 171.

```lean
def DepositLayer1Statement10 : Prop :=
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  Fixed10 →
  entryIx.data.slice = data →
  pool ≠ token → Function.Injective (fun i => (a i).key) →
  (a 1).owner = pool → (a 2).owner = pool →
  SamePageEntry10 root.pre (a 1).key n →
  NonNative3 token (root.pre (a 6).key) →
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
  AspisContracts.EntryData cells (EntrySlice10 a) root →
  AspisContracts.EntryLamports lamports (EntrySlice10 a) root →
  AspisContracts.EntryOwner (EntrySlice10 a) root →
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
  ReadMetadata10 cells lamports (EntrySlice10 a) →
  AtSuccessfulSites10 pool token a data root →
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token →
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (EntrySlice10 a) root →
  AspisContracts.RuntimeStackHeight.stackHeightAt
    (fun _ => processor.runtime_stack_height_v1) [root] 0 entryIx (EntrySlice10 a) root depth →
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
  depth = top → top = 1#usize →
  AllCallsSucceeded root →
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (EntrySlice10 a) data rent runtime =
    .ok (.Ok (),runtimeOut) →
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
```

### AspisDepositExecution14.lean

Source line 13.

```lean
def Closed14 : Prop :=
  MasterCodecGoal12 ∧ NoteCommitmentGoal12 ∧ DepositLaneGoal12 ∧
  SingleOutputGoal12 ∧ EntryLaneCodecGoal12 ∧ PrepareAppendGoal12 ∧ DigestEncodingGoal12 ∧
  PageImageDecodesGoal13 ∧ RootLocationGoal12
```

Source line 18.

```lean
def TokenIndex14 (i : Fin 3) : Fin 8 := if i = 0 then 3 else if i = 1 then 4 else 6
```

Source line 22.

```lean
def Obs14
    (pool token loader vaultAuthority : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes laneBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (pageBump vaultBump authorityBump : U8)
    (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (pageImage : Array U8 8256#usize) (rootBytes : Array U8 32#usize)
    (inputs : pair_forest.DepositInputsV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit) : Prop :=
  ObsLoad13 pool a inputs.master inputs.lane masterImage laneImage (g 0) (g 1) (r 0) (r 1) ∧
  ObsSelect14 pool a laneBytes pageImage pageBump (g 2) (r 2) ∧
  ObsPlan14 pool token loader vaultAuthority a poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes
    vaultBump authorityBump base (fun i => g (TokenIndex14 i)) (fun i => r (TokenIndex14 i)) ∧
  ObsSettle14 token a cells lamports base (Head14 mint sourceAuthorityBytes) (Head14 mint vaultAuthorityBytes) back ∧
  ObsWrite13 a inputs rootBytes pageImage (g 2) (r 2) ∧
  (∀ j, solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data))) ∧
  (∀ j, solana_account_info.AccountInfo.data_is_empty (a j) = .ok (decide ((cells (a j).data).val = []))) ∧
  (∀ j, solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports)) ∧
  processor.runtime_stack_height_v1 = .ok (1#usize) ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize)
```

### AspisDepositRelativeWitness14.lean

Source line 12.

```lean
def NonzeroKeyDomain14 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) : Prop :=
  ∀ zero, solana_pubkey.Pubkey.new_from_array (Array.repeat 32#usize (0#u8)) = .ok zero →
    (a 0).key ≠ zero ∧ (a 3).key ≠ zero ∧ token ≠ zero
```

Source line 16.

```lean
def EntryImages14 (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 7 → Array U8 32#usize) (masterImage : Array U8 384#usize)
    (laneImage : Array U8 768#usize) (pageImage : Array U8 8256#usize) (i : Fin 8) : Slice U8 :=
  if i = 0 then Array.to_slice masterImage else if i = 1 then Array.to_slice laneImage
  else if i = 2 then Array.to_slice pageImage else if i = 3 then Array.to_slice MintImage14
  else if i = 4 then (TokenImage10 base token (Head14 (bytes 3) (bytes 4)) (1#u8)).copied_data.deref
  else if i = 6 then (TokenImage10 base token (Head14 (bytes 3) (bytes 5)) (0#u8)).copied_data.deref
  else Slice.from [] (by simp)
```

### AspisDepositConsistency14.lean

Source line 13.

```lean
def PubkeyBytesTotality14 : Prop :=
  ∀ key : solana_pubkey.Pubkey, ∃ bytes : Array U8 32#usize,
    solana_pubkey.Pubkey.to_bytes key = .ok bytes
```

Source line 17.

```lean
def Assignments14 {I A B : Type} (sites : List I) (args : I → A) (results : I → B) : List (A × B) :=
  sites.map (fun i => (args i,results i))
```

Source line 37.

```lean
def KeyAssignments14 (keys : Fin 7 → solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize) : Prop :=
  Functional13 (Assignments14 [0,0,1,2,3,3,4,4,5,5,6] keys (fun i => Result.ok (bytes i))) ∧
  Functional13 (Assignments14 [0,1,2,3,3,3,3,4,4,5,5,6,6,6,6,6,6,6,6,6,6]
    bytes (fun i => Result.ok (keys i))) ∧
  Functional13 (Assignments14 [0,0,0,1] keys (fun i => Result.ok (Array.to_slice (bytes i)))) ∧
  (∀ i j, bytes i = bytes j → keys i = keys j)
```

Source line 65.

```lean
def Cells14 (a : Fin 8 → solana_account_info.AccountInfo) (images : Fin 8 → Slice U8) : PoolCellBytes :=
  fun cell => if h : ∃ i, (a i).data = cell then images (Classical.choose h) else Slice.from [] (by simp)
```

Source line 78.

```lean
def BorrowSites14 : List (Fin 8) := [0,1,1,1,2,2,3,4,6]
```

Source line 80.

```lean
def BorrowAssignments14 (a : Fin 8 → solana_account_info.AccountInfo)
    (images : Fin 8 → Slice U8) (g : Fin 8 → Guard14) (r : Fin 8 → Release14) : Prop :=
  Functional13 (Assignments14 BorrowSites14 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 BorrowSites14 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 BorrowSites14 (fun i => (a i).data) images) ∧
  (∀ i ∈ BorrowSites14, images i = Cells14 a images (a i).data)
```

### AspisDepositObsConsistent14.lean

Source line 18.

```lean
def OtherAssignments14 (token loader : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (images : Fin 8 → Slice U8)
    (lamports : PoolCellLamports) (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) : Prop :=
  Functional13 (Assignments14 [4,3,6,5,7] a (fun i => Result.ok (a i,back i))) ∧
  Functional13 [(((Plan14 token a).instruction,SettlementSlice10 a,0#usize,2#usize),
    Result.ok (core.result.Result.Ok (sourceCopy,vaultCopy) :
      core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError))] ∧
  Functional13 (Assignments14 ([0,1,2] : List (Fin 3))
    (fun i => if i = 0 then (a 1,0#usize,768#usize,Array.to_slice inputs.next_lane_image)
      else if i = 1 then (a 2,128#usize,160#usize,Array.to_slice rootBytes)
      else (a 2,56#usize,58#usize,Array.to_slice (core.num.U16.to_le_bytes (U16.wrapping_add (2#u16) (1#u16)))))
    (fun _ => Result.ok (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError))) ∧
  Functional13 (Assignments14 [0,1,2,3,4,5,6,7] a (fun i => Result.ok (Slice.len (images i)))) ∧
  Functional13 (Assignments14 [0,1,2,3,4,5,6,7] a (fun i => Result.ok (decide ((images i).val = [])))) ∧
  Functional13 (Assignments14 [0,1,2,3,4,5,6,7] a (fun i => Result.ok (lamports (a i).lamports))) ∧
  Functional13 [((),Result.ok token)] ∧
  Functional13 [((),Result.ok loader)] ∧
  Functional13 [((),Result.ok (1#usize))] ∧
  Functional13 [((),Result.ok (1#usize))] ∧
  (∀ i ∈ ([4,3,6,5,7] : List (Fin 8)), (a i,back i).1 = a i)
```

Source line 57.

```lean
def KeyRoles14 (token authority zero : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (i : Fin 7) : solana_pubkey.Pubkey :=
  if i = 0 then (a 0).key else if i = 1 then (a 1).key else if i = 2 then token
  else if i = 3 then (a 3).key else if i = 4 then (a 5).key else if i = 5 then authority else zero
```

Source line 65.

```lean
def ObsConsistent13 (pool token loader authority zero : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (bytes : Fin 7 → Array U8 32#usize)
    (images : Fin 8 → Slice U8) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (lamports : PoolCellLamports) (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab : U8) : Prop :=
  BorrowAssignments14 a images g r ∧
  KeyAssignments14 (KeyRoles14 token authority zero a) bytes ∧
  PdaAssignments14 pool authority a inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
    inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab ∧
  OtherAssignments14 token loader a images lamports back inputs rootBytes sourceCopy vaultCopy
```

