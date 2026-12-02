import AspisDepositWire10

/-! Relative one-execution hypothesis witness. The emitted handler-success
equation is deliberately not a theorem. Supplied infos carry the handles;
no Rc/RefCell inhabitant or SDK success is fabricated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix10
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix2 AspisRefine.BorrowFix3
open AspisRefine.Pool.VaultCons AspisRefine.BorrowFix6Corrected
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

abbrev Snapshot10 := pair_forest.DepositInputsV1 × history.RootPageHeaderV1 ×
  vault.LegacyDepositTransferPlanV1 × history.RootPageAppendOneV1

def SnapshotExists10 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) : Prop :=
  ∃ s : Snapshot10, SourceSites10 pool a OneData10 s.1 s.2.1 s.2.2.1 s.2.2.2

/-- Total witness data. When successful source snapshots exist they are used;
otherwise this is the same real-width one-unit trace shape. The remaining
handler-success equation, if discharged, selects the actual source branch. -/
def Chosen10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) :
    solana_instruction.Instruction × Array U8 768#usize × history.RootPageAppendOneV1 :=
  if h : SnapshotExists10 pool a then
    let s := Classical.choose h
    (s.2.2.1.instruction,s.1.next_lane_image,s.2.2.2)
  else
    (transferOne2 token (a 4).key (a 3).key (a 6).key (a 5).key,lane,
      ⟨128#usize,160#usize,pageRoot,56#usize,58#usize,Array.make 2#usize [3#u8,0#u8]⟩)

theorem chosen_sites10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (plan : vault.LegacyDepositTransferPlanV1) (append : history.RootPageAppendOneV1)
    (source : SourceSites10 pool a OneData10 inputs header plan append) :
    Chosen10 pool token a lane pageRoot = (plan.instruction,inputs.next_lane_image,append) := by
  have hExists : SnapshotExists10 pool a := ⟨(inputs,header,plan,append),source⟩
  unfold Chosen10
  rw [dif_pos hExists]
  have selected := Classical.choose_spec hExists
  obtain ⟨si,sh,sp,sa⟩ := source_sites_unique10 pool a OneData10 _ inputs _ header _ plan _ append selected source
  simp only [si,sp,sa]

theorem chosen_wire10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metaRow : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) :
    (Chosen10 pool token a lane pageRoot).1.program_id = token ∧
    ((∀ s : Snapshot10, SourceSites10 pool a OneData10 s.1 s.2.1 s.2.2.1 s.2.2.2 →
        s.2.2.1.decimals.val ≤ 6) →
      instructionOp3 ((Chosen10 pool token a lane pageRoot).1,[]) = some (.transfer (a 4).key (a 6).key 1)) := by
  unfold Chosen10
  split
  next hExists =>
    have selected := Classical.choose_spec hExists
    have w := plan_wire_one10 pool token a unique _ _ eqRow metaRow tokenId
      (loaded_amount10 pool a _ selected.1) selected.2.2.1
    exact ⟨w.1,fun small => w.2 (small _ selected)⟩
  next absent => exact ⟨rfl,fun _ => transfer_one_decodes2 token (a 4).key (a 3).key (a 6).key (a 5).key⟩

/-- Entry instruction values are explicit terms in the supplied metadata. -/
def EntryInstruction10 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) :
    solana_instruction.Instruction :=
  { program_id := pool
    accounts := ⟨Array.to_slice (Array.make 8#usize
      [⟨(a 0).key,(a 0).is_signer,(a 0).is_writable⟩,
       ⟨(a 1).key,(a 1).is_signer,(a 1).is_writable⟩,
       ⟨(a 2).key,(a 2).is_signer,(a 2).is_writable⟩,
       ⟨(a 3).key,(a 3).is_signer,(a 3).is_writable⟩,
       ⟨(a 4).key,(a 4).is_signer,(a 4).is_writable⟩,
       ⟨(a 5).key,(a 5).is_signer,(a 5).is_writable⟩,
       ⟨(a 6).key,(a 6).is_signer,(a 6).is_writable⟩,
       ⟨(a 7).key,(a 7).is_signer,(a 7).is_writable⟩])⟩
    data := ⟨OneData10⟩ }

def PutData10 (base : account_write.AccountCopyV1) (bytes : Slice U8) : account_write.AccountCopyV1 :=
  {base with copied_data := ⟨bytes⟩}

theorem amount_from_data10 (base tokenBase : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (headBytes : Array U8 64#usize) (n : U8)
    (same : base.copied_data.deref = (TokenImage10 tokenBase token headBytes n).copied_data.deref) :
    vaultAmount1 base = some n.val := by
  have observed := (token_image_amount10 tokenBase token headBytes n).2
  simpa only [vaultAmount1,same] using observed

/-- The background bank is arbitrary; only supplied entry accounts are
reconstructed. In particular, unpassed executable/program accounts are not
replaced by a uniform synthetic account. -/
def EntryWorld10 (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState) : PhysicalAccountState := fun key =>
  if h : ∃ i, (a i).key = key then InfoCopy10 cells lamports (a (Classical.choose h)) else rest key

theorem entry_world_at10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState) (i : Fin 8) :
    EntryWorld10 a cells lamports rest (a i).key = InfoCopy10 cells lamports (a i) := by
  unfold EntryWorld10
  split
  next h => rw [unique (Classical.choose_spec h)]
  next h => exact False.elim (h ⟨i,rfl⟩)

theorem entry_world_rows10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (after : PhysicalAccountState) (body : Execution21) :
    let root := Execution21.call ix (EntrySlice10 a) [] (EntryWorld10 a cells lamports rest) after true body
    AspisContracts.EntryData cells (EntrySlice10 a) root ∧
    AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
    AspisContracts.EntryOwner (EntrySlice10 a) root := by
  dsimp only
  have atEntry := entry_world_at10 a unique cells lamports rest
  refine ⟨?_,?_,?_⟩
  all_goals intro i x member; obtain ⟨j,rfl⟩ := entry_selected10 a i x member
  · change cells (a j).data = (EntryWorld10 a cells lamports rest (a j).key).copied_data.deref
    rw [atEntry j]; simp [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val]
  · change lamports (a j).lamports = (EntryWorld10 a cells lamports rest (a j).key).copied_lamports
    rw [atEntry j]; rfl
  · change (EntryWorld10 a cells lamports rest (a j).key).copied_owner = _
    rw [atEntry j]; rfl

theorem entry_read10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (j : Fin 8) (guard release bytes)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (a j) = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    (EntryWorld10 a cells lamports rest (a j).key).copied_data.deref = bytes := by
  rw [entry_world_at10 a unique cells lamports rest j]
  have same := carried (a j) guard release bytes borrow read
  simpa [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val] using same.symm

theorem transfer_one_observations10 (token src dst : solana_pubkey.Pubkey) (different : src ≠ dst)
    (b c : PhysicalAccountState)
    (beforeSource : vaultAmount1 (b src) = some 1) (beforeVault : vaultAmount1 (b dst) = some 0)
    (afterSource : vaultAmount1 (c src) = some 0) (afterVault : vaultAmount1 (c dst) = some 1)
    (frame : ∀ key, key ≠ src → key ≠ dst → c key = b key) :
    ∀ key, NonNative3 token (b key) → RawEffect3 (.transfer src dst 1) key (b key) (c key) := by
  intro key domain
  by_cases hs : key = src
  · subst key
    refine ⟨1,beforeSource,by norm_num,0,afterSource,by norm_num,?_,?_⟩
    · simp [movement3,different,Ne.symm different]
    · simp [movement3,different,Ne.symm different]
  · by_cases hd : key = dst
    · subst key
      refine ⟨0,beforeVault,by norm_num,1,afterVault,by norm_num,?_,?_⟩
      · simp [movement3,different,Ne.symm different]
      · simp [movement3,different,Ne.symm different]
    · rw [frame key hs hd]
      exact unchanged_transfer10 token src dst key 1 different hs hd (b key) domain

def SourceCopy10 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (headBytes : Array U8 64#usize) : account_write.AccountCopyV1 :=
  PutData10 (InfoCopy10 cells lamports (a 4)) (TokenImage10 base token headBytes 0#u8).copied_data.deref

def VaultCopy10 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (headBytes : Array U8 64#usize) : account_write.AccountCopyV1 :=
  PutData10 (InfoCopy10 cells lamports (a 6)) (TokenImage10 base token headBytes 1#u8).copied_data.deref

def CpiAfter10 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) : PhysicalAccountState :=
  CopiesPost10 a (EntryWorld10 a cells lamports rest)
    (SourceCopy10 token a cells lamports base sourceHead) (VaultCopy10 token a cells lamports base vaultHead)

def LaneAfter10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) : PhysicalAccountState :=
  Splice10 (a 1) 0#usize 768#usize (Array.to_slice (Chosen10 pool token a lane pageRoot).2.1)
    (CpiAfter10 token a cells lamports base rest sourceHead vaultHead)

def PageRootAfter10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) : PhysicalAccountState :=
  let append := (Chosen10 pool token a lane pageRoot).2.2
  Splice10 (a 2) append.root_start append.root_end (Array.to_slice append.root_bytes)
    (LaneAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot)

def FinalAfter10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) : PhysicalAccountState :=
  let append := (Chosen10 pool token a lane pageRoot).2.2
  Splice10 (a 2) append.filled_start append.filled_end (Array.to_slice append.filled_bytes)
    (PageRootAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot)

def WitnessRoot10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) : Execution21 :=
  let b := EntryWorld10 a cells lamports rest
  let c := CpiAfter10 token a cells lamports base rest sourceHead vaultHead
  let w1 := LaneAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
  let w2 := PageRootAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
  let w3 := FinalAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
  .call (EntryInstruction10 pool a) (EntrySlice10 a) [] b w3 true
    (Body10 (Chosen10 pool token a lane pageRoot).1 (SettlementSlice10 a) [(a 5).key]
      b c w1 w2 w3 (.atom b c))

/-- The ONE remaining satisfier-only equation. Neither it nor any Layer 1
conclusion is proved by this round. Rent and runtime values are explicit. -/
def HandlerSuccess10 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) : Prop :=
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (EntrySlice10 a) OneData10 rent runtime =
    .ok (.Ok (),runtimeOut)

/-- Every antecedent of DepositLayer1Statement10 for this supplied execution,
except the handler equation. This is expanded in the round record. -/
def HypothesesExceptHandler10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (root : Execution21) : Prop :=
  Fixed10 ∧ (EntryInstruction10 pool a).data.slice = OneData10 ∧
  pool ≠ token ∧ Function.Injective (fun i => (a i).key) ∧
  (a 1).owner = pool ∧ (a 2).owner = pool ∧
  SamePageEntry10 root.pre (a 1).key 1 ∧
  NonNative3 token (root.pre (a 6).key) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (EntrySlice10 a) root ∧
  AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
  AspisContracts.EntryOwner (EntrySlice10 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (EntrySlice10 a) ∧
  AtSuccessfulSites10 pool token a OneData10 root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  ReachedInvocation [root] 0 (EntryInstruction10 pool a) (EntrySlice10 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
    [root] 0 (EntryInstruction10 pool a) (EntrySlice10 a) root (1#usize) ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize) ∧
  (1#usize) = 1#usize ∧ (1#usize) = 1#usize ∧ AllCallsSucceeded root

/-- The positive write observations are supplied one by one, rather than
assumed as a source-handler outcome. -/
def WriteSuccesses10 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) : Prop :=
  let site := Chosen10 pool token a lane pageRoot
  account_write.write_account_data_v1 (a 1) 0#usize 768#usize (Array.to_slice site.2.1) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 2) site.2.2.root_start site.2.2.root_end
    (Array.to_slice site.2.2.root_bytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 2) site.2.2.filled_start site.2.2.filled_end
    (Array.to_slice site.2.2.filled_bytes) = .ok (.Ok ())


/-- The copy, amount and three write rows hold together for the same
source-selected occurrence. Source guards do not supply physical effects. -/
theorem sites_joint10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metaRow : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (small : ∀ s : Snapshot10, SourceSites10 pool a OneData10 s.1 s.2.1 s.2.2.1 s.2.2.2 →
      s.2.2.1.decimals.val ≤ 6)
    (beforeSource : vaultAmount1 (EntryWorld10 a cells lamports rest (a 4).key) = some 1)
    (beforeVault : vaultAmount1 (EntryWorld10 a cells lamports rest (a 6).key) = some 0)
    (copySdk : account_write.invoke_copy_two_v1 (Chosen10 pool token a lane pageRoot).1
      (SettlementSlice10 a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 token a cells lamports base sourceHead,VaultCopy10 token a cells lamports base vaultHead))) :
    AtSuccessfulSites10 pool token a OneData10
      (WitnessRoot10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot) := by
  let b := EntryWorld10 a cells lamports rest
  let c := CpiAfter10 token a cells lamports base rest sourceHead vaultHead
  let w1 := LaneAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
  let w2 := PageRootAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
  let w3 := FinalAfter10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
  let ix := (Chosen10 pool token a lane pageRoot).1
  let child := Execution21.call ix (SettlementSlice10 a) [(a 5).key] b c true (.atom b c)
  have different : (a 4).key ≠ (a 6).key := by
    intro h; have wrong := congrArg Fin.val (unique h); norm_num at wrong
  have sourceAt : c (a 4).key = SourceCopy10 token a cells lamports base sourceHead := by
    simp [c,CpiAfter10,CopiesPost10]
  have vaultAt : c (a 6).key = VaultCopy10 token a cells lamports base vaultHead := by
    simp [c,CpiAfter10,CopiesPost10,Ne.symm different]
  have afterSource : vaultAmount1 (c (a 4).key) = some 0 := by
    rw [sourceAt]
    exact amount_from_data10 _ base token sourceHead 0#u8 (by
      simp [SourceCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have afterVault : vaultAmount1 (c (a 6).key) = some 1 := by
    rw [vaultAt]
    exact amount_from_data10 _ base token vaultHead 1#u8 (by
      simp [VaultCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have raw := transfer_one_observations10 token (a 4).key (a 6).key different b c
    beforeSource beforeVault afterSource afterVault (by
      intro key hs hd; simp [c,CpiAfter10,CopiesPost10,hs,hd,b])
  have copyRow := (copy_joint10 a ix [(a 5).key] b c (.atom b c)
    (SourceCopy10 token a cells lamports base sourceHead) (VaultCopy10 token a cells lamports base vaultHead)
    copySdk (by rw [sourceAt]) (by rw [vaultAt])).2
  have amountRow : AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0 ix
      (SettlementSlice10 a) child := by
    intro _ _ key domain
    exact ⟨.transfer (a 4).key (a 6).key 1,
      (chosen_wire10 pool token a unique lane pageRoot eqRow metaRow tokenId).2 small,raw key domain⟩
  intro inputs header plan append source
  have selected := chosen_sites10 pool token a lane pageRoot inputs header plan append source
  have wire := congrArg Prod.fst selected
  have laneSame := congrArg (fun x => x.2.1) selected
  have appendSame := congrArg (fun x => x.2.2) selected
  dsimp only at wire laneSame appendSame
  refine ⟨b,c,w1,w2,w3,.atom b c,[(a 5).key],EntryInstruction10 pool a,rfl,?_,?_,?_,?_,?_⟩
  · change Execution21.call _ _ _ _ _ _ _ = _
    rw [wire]
  · simpa only [child,ix,wire] using And.intro copyRow amountRow
  · rw [← laneSame]
    exact write_joint10 _ _ _ _ _
  · rw [← appendSame]
    exact write_joint10 _ _ _ _ _
  · rw [← appendSame]
    exact write_joint10 _ _ _ _ _

#print axioms sites_joint10


/-- Joint satisfier of EVERY antecedent except the emitted handler equation.
The AccountInfos, their opaque handles and SDK successes are SUPPLIED. None
of these successes is inferred from a physical model or from another run.
The metadata observations range over the eight actual entry accounts. -/
theorem one_execution_satisfier_except_handler10
    (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize)
    (laneHeader : Array U8 88#usize) (laneTail : Array U8 672#usize)
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize)
    (fixed : Fixed10) (programsDifferent : pool ≠ token)
    (small : ∀ s : Snapshot10, SourceSites10 pool a OneData10 s.1 s.2.1 s.2.2.1 s.2.2.2 →
      s.2.2.1.decimals.val ≤ 6)
    (unique : Function.Injective (fun i => (a i).key))
    (laneOwner : (a 1).owner = pool) (pageOwner : (a 2).owner = pool)
    (vaultOwner : (a 6).owner = token)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (sourceGuard vaultGuard laneGuard : core.cell.Ref (Slice U8))
    (sourceRelease vaultRelease laneRelease :
      core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (sourceBorrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok sourceGuard,sourceRelease))
    (sourceRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref sourceGuard =
      .ok (TokenImage10 base token sourceHead 1#u8).copied_data.deref)
    (vaultBorrow : solana_account_info.AccountInfo.try_borrow_data (a 6) = .ok (.Ok vaultGuard,vaultRelease))
    (vaultRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref vaultGuard =
      .ok (TokenImage10 base token vaultHead 0#u8).copied_data.deref)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok laneGuard,laneRelease))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref laneGuard = .ok (LaneCounter10 laneHeader laneTail))
    (lengths : ∀ j, solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data)))
    (empty : ∀ j, solana_account_info.AccountInfo.data_is_empty (a j) = .ok (decide ((cells (a j).data).val = [])))
    (balances : ∀ j, solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports))
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (heightSdk : processor.runtime_stack_height_v1 = .ok (1#usize))
    (topSdk : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize))
    (back4 back3 back6 back5 back7 : solana_account_info.AccountInfo → Unit)
    (clone4 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (a 4,back4))
    (clone3 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (a 3,back3))
    (clone6 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 6) = .ok (a 6,back6))
    (clone5 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (a 5,back5))
    (clone7 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 7) = .ok (a 7,back7))
    (copySdk : account_write.invoke_copy_two_v1 (Chosen10 pool token a lane pageRoot).1
      (SettlementSlice10 a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 token a cells lamports base sourceHead,VaultCopy10 token a cells lamports base vaultHead)))
    (writeLane : account_write.write_account_data_v1 (a 1) 0#usize 768#usize
      (Array.to_slice (Chosen10 pool token a lane pageRoot).2.1) = .ok (.Ok ()))
    (writeRoot : account_write.write_account_data_v1 (a 2)
      (Chosen10 pool token a lane pageRoot).2.2.root_start (Chosen10 pool token a lane pageRoot).2.2.root_end
      (Array.to_slice (Chosen10 pool token a lane pageRoot).2.2.root_bytes) = .ok (.Ok ()))
    (writeFilled : account_write.write_account_data_v1 (a 2)
      (Chosen10 pool token a lane pageRoot).2.2.filled_start (Chosen10 pool token a lane pageRoot).2.2.filled_end
      (Array.to_slice (Chosen10 pool token a lane pageRoot).2.2.filled_bytes) = .ok (.Ok ())) :
    let root := WitnessRoot10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
    HypothesesExceptHandler10 pool token a cells lamports root ∧
    WriteSuccesses10 pool token a lane pageRoot ∧
    (∃ back, vault.exact_transfer_account_infos_v1 (TokenSlice10 a) =
      .ok (.Ok (Array.make 5#usize [a 4,a 3,a 6,a 5,a 7]),back)) ∧
    (EntrySlice10 a).val.length = 8 ∧ (SettlementSlice10 a).val.length = 5 ∧
    vaultAmount1 (root.pre (a 6).key) = some 0 ∧
    vaultAmount1 (CpiAfter10 token a cells lamports base rest sourceHead vaultHead (a 6).key) = some 1 := by
  dsimp only
  let root := WitnessRoot10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot
  have sourceData := entry_read10 a unique cells lamports rest carried 4 _ _ _ sourceBorrow sourceRead
  have vaultData := entry_read10 a unique cells lamports rest carried 6 _ _ _ vaultBorrow vaultRead
  have laneData := entry_read10 a unique cells lamports rest carried 1 _ _ _ laneBorrow laneRead
  have sourceAmount : vaultAmount1 (EntryWorld10 a cells lamports rest (a 4).key) = some 1 :=
    amount_from_data10 _ base token sourceHead 1#u8 sourceData
  have vaultAmount : vaultAmount1 (EntryWorld10 a cells lamports rest (a 6).key) = some 0 :=
    amount_from_data10 _ base token vaultHead 0#u8 vaultData
  have samePage : SamePageEntry10 root.pre (a 1).key 1 := by
    change SamePageEntry10 (EntryWorld10 a cells lamports rest) (a 1).key 1
    unfold SamePageEntry10
    rw [laneData]
    exact ⟨(lane_counter10 laneHeader laneTail).1,(lane_counter10 laneHeader laneTail).2,
      by norm_num,by norm_num,by norm_num⟩
  have domain : NonNative3 token (root.pre (a 6).key) := by
    change NonNative3 token (EntryWorld10 a cells lamports rest (a 6).key)
    have imageDomain := (token_image_amount10 base token vaultHead 0#u8).1
    refine ⟨?_,?_,?_,?_⟩
    · rw [entry_world_at10 a unique cells lamports rest 6]; exact vaultOwner
    · simpa only [vaultData] using imageDomain.2.1
    · simpa only [vaultData] using imageDomain.2.2.1
    · simpa only [vaultData] using imageDomain.2.2.2
  have entryRows : AspisContracts.EntryData cells (EntrySlice10 a) root ∧
      AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
      AspisContracts.EntryOwner (EntrySlice10 a) root := by
    exact entry_world_rows10 a unique cells lamports rest (EntryInstruction10 pool a) _ _
  have sites := sites_joint10 pool token a unique cells lamports base rest sourceHead vaultHead lane pageRoot
    fixed.1 fixed.2.2.1 tokenId small sourceAmount vaultAmount copySdk
  have rootReached : ReachedInvocation [root] 0 (EntryInstruction10 pool a) (EntrySlice10 a) root :=
    ⟨rfl,[],_,_,true,_,rfl⟩
  have hypotheses : HypothesesExceptHandler10 pool token a cells lamports root := by
    refine ⟨fixed,rfl,programsDifferent,unique,laneOwner,pageOwner,samePage,domain,carried,
      entryRows.1,entryRows.2.1,entryRows.2.2,cloneRow,
      metadata_joint10 a cells lamports lengths empty balances,sites,tokenId,rootReached,?_,topSdk,rfl,rfl,?_⟩
    · intro _; exact heightSdk
    · simp [root,WitnessRoot10,Body10,AllCallsSucceeded]
  refine ⟨hypotheses,⟨writeLane,writeRoot,writeFilled⟩,
    settlement_infos10 a unique fixed.1 _ _ _ _ _ clone4 clone3 clone6 clone5 clone7,
    (slice_widths10 a).1,(slice_widths10 a).2.2.1,vaultAmount,?_⟩
  have different : (a 6).key ≠ (a 4).key := by
    intro h; have wrong := congrArg Fin.val (unique h); norm_num at wrong
  simp only [CpiAfter10,CopiesPost10,if_neg different,if_pos rfl]
  exact amount_from_data10 _ base token vaultHead 1#u8 (by
    simp [VaultCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])

/-- Nonvacuity of the selected Token occurrence does not depend on a
successful source guard or on HandlerSuccess10. -/
theorem witness_child_reached10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) :
    let b := EntryWorld10 a cells lamports rest
    let c := CpiAfter10 token a cells lamports base rest sourceHead vaultHead
    let ix := (Chosen10 pool token a lane pageRoot).1
    let child := Execution21.call ix (SettlementSlice10 a) [(a 5).key] b c true (.atom b c)
    ReachedCall [child] 0 ix (SettlementSlice10 a) child ∧
    Slice.index_usize (SettlementSlice10 a) 0#usize = .ok (a 4) ∧
    Slice.index_usize (SettlementSlice10 a) 2#usize = .ok (a 6) := by
  exact ⟨⟨rfl,[(a 5).key],_,_,_,rfl⟩,(slice_widths10 a).2.2.2.1,(slice_widths10 a).2.2.2.2⟩

#print axioms witness_child_reached10
#print axioms one_execution_satisfier_except_handler10

#print axioms chosen_sites10
#print axioms chosen_wire10
#print axioms amount_from_data10
#print axioms entry_world_at10
#print axioms entry_world_rows10
#print axioms entry_read10
#print axioms transfer_one_observations10
end AspisRefine.BorrowFix10
end
