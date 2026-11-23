import AspisRolloverWhole30

/-! Round 31. A trace that satisfies `Antecedent26 .rollover`, `CpiFrames26`,
candidate row S and the metas bound `SysMetas30` after a System call, but whose
`Frames4` fails: the page the System call leaves behind is shorter than the
page-prefix write, so the write guard is vacuous, and the final state changes
the vault data. The trace is the round 30 witness trace with the page state
after the System call replaced by an empty page, and with the vault data
emptied in the final state. It is the round 30 finding "without `ReadBack30`
the `Frames4` page-write guard cannot be derived", compiled. -/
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
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28
open AspisRefine.PoolHash3 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The page left behind by the System call in the finding: empty. -/
def ShortPage31 (c : Ctx30) : account_write.AccountCopyV1 :=
  ⟨c.pool,c.lam,⟨Array.to_slice (zeroBytes3 0#usize)⟩⟩

def EmptyData31 : alloc.vec.Vec U8 := ⟨Array.to_slice (zeroBytes3 0#usize)⟩

def b'31 (c : Ctx30) : PhysicalAccountState := fun key =>
  if key = (c.a 3).key then ShortPage31 c
  else if key = (c.a 9).key then
    {b30 c key with copied_lamports := U64.wrapping_sub (b30 c key).copied_lamports c.required}
  else b30 c key

def c31 (c : Ctx30) : PhysicalAccountState :=
  CopiesPost10 c.V (b'31 c) (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead)
    (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)

def w1_31 (c : Ctx30) : PhysicalAccountState :=
  Splice10 (c.a 1) 0#usize 768#usize (Array.to_slice c.next) (c31 c)

/-- The final state: the vault data is emptied. -/
def w2_31 (c : Ctx30) : PhysicalAccountState := fun key =>
  if key = (c.a 7).key then {w1_31 c key with copied_data := EmptyData31} else w1_31 c key

def sysCall31 (c : Ctx30) : Execution21 :=
  .call c.ix (SystemInfos26 (layout26 .rollover) c.a) [(c.a 9).key,(c.a 3).key] (b30 c) (b'31 c) true
    (.atom (b30 c) (b'31 c))

def tokenCall31 (c : Ctx30) : Execution21 :=
  .call (Plan14 c.token c.V).instruction (Settle26 (layout26 .rollover) c.a) [(c.a 6).key] (b'31 c) (c31 c) true
    (.atom (b'31 c) (c31 c))

def RolloverRoot31 (c : Ctx30) : Execution21 :=
  .call (EntryInstruction30 c.pool c.a) (Entry26 (layout26 .rollover) c.a) [] (b30 c) (w2_31 c) true
    (Body26 [sysCall31 c] (tokenCall31 c) (.seq (.atom (c31 c) (w1_31 c)) (.atom (w1_31 c) (w2_31 c))))

theorem sites31 (system : solana_pubkey.Pubkey) (c : Ctx30) (d : Distinct30 c.a) (window : Window30 c.a c.V)
    (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (ours : SourceSites26 c.pool .rollover c.a OneData10 inputs .CreateOrAllocateSystemOwned bump
      (Plan14 c.token c.V) (Array.to_slice c.prefixBytes))
    (nextSame : inputs.next_lane_image = c.next)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (builderRow : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
    (builder : solana_system_interface.instruction.create_account (c.a 9).key (c.a 3).key c.required 8256#u64
      c.pool = .ok c.ix)
    (beforeSource : vaultAmount1 (b30 c (c.V 4).key) = some 1)
    (beforeVault : vaultAmount1 (b30 c (c.V 6).key) = some 0)
    (copySdk : account_write.invoke_copy_two_v1 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .rollover) c.a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead,
         VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead))) :
    AtSuccessfulSites26 c.pool c.token system .rollover c.a OneData10 (RolloverRoot31 c) := by
  obtain ⟨w3,w4,w5,w6,w7⟩ := window
  have kSource : (c.V 4).key = (c.a 5).key := by rw [w4]
  have kVault : (c.V 6).key = (c.a 7).key := by rw [w6]
  have kMint : (c.V 3).key = (c.a 4).key := by rw [w3]
  have kAuth : (c.V 5).key = (c.a 6).key := by rw [w5]
  have different : (c.V 4).key ≠ (c.V 6).key := by
    rw [kSource,kVault]; exact ne30 c.a d 5 7 (by omega) (by omega) (by omega)
  have sourcePage : (c.V 4).key ≠ (c.a 3).key := by
    rw [kSource]; exact ne30 c.a d 5 3 (by omega) (by omega) (by omega)
  have vaultPage : (c.V 6).key ≠ (c.a 3).key := by
    rw [kVault]; exact ne30 c.a d 7 3 (by omega) (by omega) (by omega)
  have sourcePayer : (c.V 4).key ≠ (c.a 9).key := by
    rw [kSource]; exact ne30 c.a d 5 9 (by omega) (by omega) (by omega)
  have vaultPayer : (c.V 6).key ≠ (c.a 9).key := by
    rw [kVault]; exact ne30 c.a d 7 9 (by omega) (by omega) (by omega)
  have sourceB' : b'31 c (c.V 4).key = b30 c (c.V 4).key := by
    simp [b'31,sourcePage,sourcePayer]
  have vaultB' : b'31 c (c.V 6).key = b30 c (c.V 6).key := by
    simp [b'31,vaultPage,vaultPayer]
  have sourceAt : c31 c (c.V 4).key = SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead := by
    simp [c31,CopiesPost10]
  have vaultAt : c31 c (c.V 6).key = VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead := by
    simp [c31,CopiesPost10,Ne.symm different]
  have afterSource : vaultAmount1 (c31 c (c.V 4).key) = some 0 := by
    rw [sourceAt]
    exact amount_from_data10 _ c.base c.token c.sourceHead 0#u8 (by
      simp [SourceCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have afterVault : vaultAmount1 (c31 c (c.V 6).key) = some 1 := by
    rw [vaultAt]
    exact amount_from_data10 _ c.base c.token c.vaultHead 1#u8 (by
      simp [VaultCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val])
  have raw := transfer_one_observations10 c.token (c.V 4).key (c.V 6).key different (b'31 c) (c31 c)
    (by rw [sourceB']; exact beforeSource) (by rw [vaultB']; exact beforeVault) afterSource afterVault (by
      intro key hs hd; simp [c31,CopiesPost10,hs,hd])
  have hs : Settle26 (layout26 .rollover) c.a = SettlementSlice10 c.V := by
    apply Slice.ext
    simp only [settle30_val,SettlementSlice10,Slice.from_val]
    rw [← w3,← w4,← w5,← w6,← w7]
  have copyRow := (copy_joint10 c.V (Plan14 c.token c.V).instruction [(c.a 6).key] (b'31 c) (c31 c)
    (.atom (b'31 c) (c31 c))
    (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead)
    (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)
    (by rw [← hs]; exact copySdk) (congrArg (fun x => x.copied_data.deref) sourceAt.symm)
    (congrArg (fun x => x.copied_data.deref) vaultAt.symm)).2
  intro inputs' prep' bump' plan' prefix' source'
  obtain ⟨ii,pp,uu,xx,ss⟩ := source_sites_unique30 c.pool c.a OneData10 _ _ _ _ _ _ _ _ _ _ ours source'
  subst ii; subst pp; subst uu; subst xx; subst ss
  obtain ⟨system',systemId',programId⟩ := builderRow _ _ _ _ _ _ builder
  have sysEq : system' = system := Result.ok_injective (systemId'.symm.trans systemId)
  subst sysEq
  refine ⟨b30 c,b'31 c,c31 c,w1_31 c,w2_31 c,[sysCall31 c],.atom (b'31 c) (c31 c),[(c.a 6).key],
    EntryInstruction30 c.pool c.a,rfl,?_,?_,rfl,?_,?_,?_⟩
  · refine ⟨Or.inl rfl,?_⟩
    intro p member
    rw [List.mem_singleton] at member
    subst p
    exact ⟨c.ix,[(c.a 9).key,(c.a 3).key],b30 c,b'31 c,.atom (b30 c) (b'31 c),rfl,programId,
      (c.a 9).key,(c.a 3).key,true,true,.create (c.a 9).key (c.a 3).key c.pool c.required 8256#u64 builder,rfl,
      Or.inl rfl⟩
  · exact ⟨rfl,rfl⟩
  · rw [hs]
    refine ⟨copyRow,?_⟩
    intro _ _ key domain
    exact ⟨.transfer (c.V 4).key (c.V 6).key 1,
      transfer_one_decodes2 c.token (c.V 4).key (c.V 3).key (c.V 6).key (c.V 5).key,raw key domain⟩
  · rw [nextSame]
    exact write_joint10 _ _ _ _ _
  · intro _ _ fits _
    exfalso
    have atPage : w1_31 c (c.a 3).key = b'31 c (c.a 3).key := by
      have pageLane : (c.a 3).key ≠ (c.a 1).key := ne30 c.a d 3 1 (by omega) (by omega) (by omega)
      have srcPage : (c.a 3).key ≠ (c.V 4).key := Ne.symm sourcePage
      have vltPage : (c.a 3).key ≠ (c.V 6).key := Ne.symm vaultPage
      simp [w1_31,Splice10,c31,CopiesPost10,pageLane,srcPage,vltPage]
    have fits' : (96#usize).val ≤ (w1_31 c (c.a 3).key).copied_data.deref.val.length := fits
    rw [atPage] at fits'
    have short : (b'31 c (c.a 3).key).copied_data.deref.val.length = 0 := by
      simp [b'31,ShortPage31,alloc.vec.Vec.deref,alloc.vec.Vec.val,zeroBytes3,Array.repeat,Array.to_slice]
    rw [short] at fits'
    have : (96#usize).val = 96 := by decide
    omega


/-- Keys outside the System instruction's metas keep their entry state. -/
theorem sys_frame31 (c : Ctx30) (d : Distinct30 c.a) (metas : SystemMetas30 c.ix (c.a 9).key (c.a 3).key) :
    ∀ key, (∀ m ∈ c.ix.accounts.val, m.pubkey ≠ key) → b'31 c key = b30 c key := by
  intro key unpassed
  obtain ⟨⟨m9,mem9,eq9⟩,⟨m3,mem3,eq3⟩,_⟩ := metas
  have k9 : key ≠ (c.a 9).key := fun h => unpassed m9 mem9 (by rw [eq9,h])
  have k3 : key ≠ (c.a 3).key := fun h => unpassed m3 mem3 (by rw [eq3,h])
  simp [b'31,k9,k3]

theorem token_frame31 (c : Ctx30) :
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [tokenCall31 c] 0 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .rollover) c.a) (tokenCall31 c) := by
  intro reached key unpassed
  have metas : (Plan14 c.token c.V).instruction.accounts.val =
      [⟨(c.V 4).key,false,true⟩,⟨(c.V 3).key,false,false⟩,⟨(c.V 6).key,false,true⟩,⟨(c.V 5).key,true,false⟩] := rfl
  rw [metas] at unpassed
  have sourceDifferent : key ≠ (c.V 4).key :=
    Ne.symm (unpassed ⟨(c.V 4).key,false,true⟩ (by simp))
  have vaultDifferent : key ≠ (c.V 6).key :=
    Ne.symm (unpassed ⟨(c.V 6).key,false,true⟩ (by simp))
  change c31 c key = b'31 c key
  simp [c31,CopiesPost10,sourceDifferent,vaultDifferent]

theorem system_frame_row31 (c : Ctx30) (d : Distinct30 c.a) (metas : SystemMetas30 c.ix (c.a 9).key (c.a 3).key) :
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [sysCall31 c] 0 c.ix
      (SystemInfos26 (layout26 .rollover) c.a) (sysCall31 c) := by
  intro reached key unpassed
  exact sys_frame31 c d metas key unpassed

theorem rollover_cpi_frames31 (c : Ctx30) (d : Distinct30 c.a)
    (metas : SystemMetas30 c.ix (c.a 9).key (c.a 3).key) : CpiFrames26 (RolloverRoot31 c) := by
  show ChildFrames26 _
  refine ⟨?_,?_,trivial,trivial⟩
  · exact system_frame_row31 c d metas
  · exact token_frame31 c

/-- Candidate row S (not adopted) at the one System call; the Token call and the
two writes need only the program ids. -/
theorem rollover_system_bodies31 (system : solana_pubkey.Pubkey) (c : Ctx30) (d : Distinct30 c.a)
    (different : system ≠ c.token) (metas : SystemMetas30 c.ix (c.a 9).key (c.a 3).key) :
    SystemBodies26 system (RolloverRoot31 c) := by
  show SysBodies26 system _
  refine ⟨?_,?_,trivial,trivial⟩
  · intro _ _
    exact ⟨rfl,rfl,sys_frame31 c d metas⟩
  · intro program
    exact absurd program (Ne.symm different)


theorem rollover_antecedent31
    (system : solana_pubkey.Pubkey) (c : Ctx30) (d : Distinct30 c.a) (window : Window30 c.a c.V)
    (rest : PhysicalAccountState) (hrest : c.rest = rest)
    (fixed : Fixed10) (programsDifferent : c.pool ≠ c.token)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (builderRow : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
    (laneOwner : (c.a 1).owner = c.pool) (pageOwner : (c.a 2).owner = c.pool)
    (nextOwner : (c.a 3).owner = system) (vaultOwner : (c.a 7).owner = c.token)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried c.cells)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : SystemMetas30 c.ix (c.a 9).key (c.a 3).key)
    (sourceGuard vaultGuard laneGuard : core.cell.Ref (Slice U8))
    (sourceRelease vaultRelease laneRelease :
      core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (sourceBorrow : solana_account_info.AccountInfo.try_borrow_data (c.a 5) = .ok (.Ok sourceGuard,sourceRelease))
    (sourceRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref sourceGuard =
      .ok (AspisRefine.BorrowFix10.TokenImage10 c.base c.token c.sourceHead 1#u8).copied_data.deref)
    (vaultBorrow : solana_account_info.AccountInfo.try_borrow_data (c.a 7) = .ok (.Ok vaultGuard,vaultRelease))
    (vaultRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref vaultGuard =
      .ok (AspisRefine.BorrowFix10.TokenImage10 c.base c.token c.vaultHead 0#u8).copied_data.deref)
    (laneImage : Array U8 768#usize)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (c.a 1) = .ok (.Ok laneGuard,laneRelease))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref laneGuard = .ok (Array.to_slice laneImage))
    (laneCounter : littleEndian1 ((laneImage.val.drop 88).take 8) = 255)
    (nextEmpty : (c.cells (c.a 3).data).val = [])
    (lengths : ∀ j, j < 11 → solana_account_info.AccountInfo.data_len (c.a j) =
      .ok (Slice.len (c.cells (c.a j).data)))
    (empty : ∀ j, j < 11 → solana_account_info.AccountInfo.data_is_empty (c.a j) =
      .ok (decide ((c.cells (c.a j).data).val = [])))
    (balances : ∀ j, j < 11 → solana_account_info.AccountInfo.impl.lamports (c.a j) =
      .ok (c.lamports (c.a j).lamports))
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok c.token)
    (heightSdk : processor.runtime_stack_height_v1 = .ok (1#usize))
    (topSdk : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize))
    (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (ours : SourceSites26 c.pool .rollover c.a OneData10 inputs .CreateOrAllocateSystemOwned bump
      (Plan14 c.token c.V) (Array.to_slice c.prefixBytes))
    (nextSame : inputs.next_lane_image = c.next)
    (builder : solana_system_interface.instruction.create_account (c.a 9).key (c.a 3).key c.required 8256#u64
      c.pool = .ok c.ix)
    (copySdk : account_write.invoke_copy_two_v1 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .rollover) c.a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead,
         VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)))
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (handler : pair_forest.process_pair_forest_deposit_with_runtime_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 c.pool (Entry30 c.a) OneData10
      rent runtime = .ok (.Ok (),runtimeOut)) :
    let root := RolloverRoot31 c
    Antecedent26 .rollover c.pool c.token system c.a OneData10 rent runtime runtimeOut c.cells c.lamports root
      (EntryInstruction30 c.pool c.a) 1#usize 1#usize ∧
    CpiFrames26 root ∧ SystemBodies26 system root := by
  dsimp only
  obtain ⟨w3,w4,w5,w6,w7⟩ := window
  have window' : Window30 c.a c.V := ⟨w3,w4,w5,w6,w7⟩
  have sourceData := entry_read30 c.a d c.cells c.lamports rest carried 5 (by omega) _ _ _ sourceBorrow sourceRead
  have vaultData := entry_read30 c.a d c.cells c.lamports rest carried 7 (by omega) _ _ _ vaultBorrow vaultRead
  have laneData := entry_read30 c.a d c.cells c.lamports rest carried 1 (by omega) _ _ _ laneBorrow laneRead
  subst hrest
  have kSource : (c.V 4).key = (c.a 5).key := by rw [w4]
  have kVault : (c.V 6).key = (c.a 7).key := by rw [w6]
  have sourceAmount : vaultAmount1 (b30 c (c.V 4).key) = some 1 := by
    rw [kSource]
    exact amount_from_data10 _ c.base c.token c.sourceHead 1#u8 sourceData
  have vaultAmount : vaultAmount1 (b30 c (c.V 6).key) = some 0 := by
    rw [kVault]
    exact amount_from_data10 _ c.base c.token c.vaultHead 0#u8 vaultData
  have mode : ModeEntry26 c.pool system .rollover c.a (RolloverRoot31 c).pre := by
    change (c.a 1).owner = c.pool ∧ (c.a 2).owner = c.pool ∧
      ∃ n : Nat, LaneNext26 (b30 c) (c.a 1).key n ∧ 0 < n ∧ n + 1 < 2^64 ∧ n / 256 ≠ (n + 1) / 256 ∧
        PageFresh26 c.pool system (b30 c) (c.a 3).key
    refine ⟨laneOwner,pageOwner,255,?_,by norm_num,by norm_num,by norm_num,Or.inl ?_⟩
    · unfold LaneNext26
      have laneEq : (b30 c (c.a 1).key).copied_data.deref = Array.to_slice laneImage := laneData
      rw [laneEq]
      refine ⟨by simp,?_⟩
      simpa [Array.to_slice] using laneCounter
    · have atPage := entry_world_at30 c.a d c.cells c.lamports c.rest 3 (by omega)
      refine ⟨?_,?_⟩
      · change (EntryWorld30 c.a c.cells c.lamports c.rest (c.a 3).key).copied_owner = system
        rw [atPage]; exact nextOwner
      · change (EntryWorld30 c.a c.cells c.lamports c.rest (c.a 3).key).copied_data.deref.val = []
        rw [atPage]
        simpa [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val] using nextEmpty
  have domain : NonNative3 c.token ((RolloverRoot31 c).pre (c.a (4 + 3)).key) := by
    change NonNative3 c.token (b30 c (c.a 7).key)
    have imageDomain := (token_image_amount10 c.base c.token c.vaultHead 0#u8).1
    refine ⟨?_,?_,?_,?_⟩
    · unfold b30; rw [entry_world_at30 c.a d c.cells c.lamports c.rest 7 (by omega)]; exact vaultOwner
    · simpa only [b30,vaultData] using imageDomain.2.1
    · simpa only [b30,vaultData] using imageDomain.2.2.1
    · simpa only [b30,vaultData] using imageDomain.2.2.2
  have entryRows : AspisContracts.EntryData c.cells (Entry30 c.a) (RolloverRoot31 c) ∧
      AspisContracts.EntryLamports c.lamports (Entry30 c.a) (RolloverRoot31 c) ∧
      AspisContracts.EntryOwner (Entry30 c.a) (RolloverRoot31 c) :=
    entry_world_rows30 c.a d c.cells c.lamports c.rest (EntryInstruction30 c.pool c.a) (w2_31 c)
      (Body26 [sysCall31 c] (tokenCall31 c) (.seq (.atom (c31 c) (w1_31 c)) (.atom (w1_31 c) (w2_31 c))))
  have sites := sites31 system c d window' inputs bump ours nextSame systemId builderRow builder
    sourceAmount vaultAmount copySdk
  refine ⟨⟨fixed,rfl,programsDifferent,systemId,fun i j hi hj h => d i j hi hj h,mode,domain,carried,
    entryRows.1,entryRows.2.1,entryRows.2.2,cloneRow,
    metadata30 c.a c.cells c.lamports lengths empty balances,sites,tokenId,⟨rfl,[],_,_,true,_,rfl⟩,?_,topSdk,rfl,rfl,?_,handler⟩,
    rollover_cpi_frames31 c d metas,
    rollover_system_bodies31 system c d ?_ metas⟩
  · intro _; exact heightSdk
  · simp [RolloverRoot31,Body26,AllCallsSucceeded,sysCall31,tokenCall31]
  · exact systemTokenRow system c.token systemId tokenId


theorem sys_eq31 (system : solana_pubkey.Pubkey) (c : Ctx30) (systemToken : system ≠ c.token)
    (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21)
    (hroot : RolloverRoot31 c = .call entryIx (Entry26 (layout26 .rollover) c.a) [] b w2 true (Body26 sys tok rest))
    (hshape : PrefixShape26 system (c.a 9) (c.a 3) (SystemInfos26 (layout26 .rollover) c.a)
      .CreateOrAllocateSystemOwned sys) :
    sys = [sysCall31 c] := by
  unfold RolloverRoot31 at hroot
  have hbody := (Execution21.call.inj hroot).2.2.2.2.2.2
  unfold Body26 at hbody
  clear hroot
  revert hbody hshape
  induction sys using List.rec with
  | nil =>
    intro hshape hbody
    exfalso
    have := hshape.1
    simp at this
  | cons p ps _ =>
    intro hshape hbody
    cases ps with
    | nil =>
      simp only [List.foldr_cons,List.foldr_nil,Execution21.seq.injEq] at hbody
      have hp := hbody.1
      simp [← hp]
    | cons p2 ps2 =>
      exfalso
      simp only [List.foldr_cons,List.foldr_nil,Execution21.seq.injEq] at hbody
      have hp2 := hbody.2.1
      obtain ⟨-,all⟩ := hshape
      obtain ⟨ix,signers,b0,c0,body0,hq,program,-⟩ := all p2 (by simp)
      rw [← hp2] at hq
      simp only [tokenCall31,Execution21.call.injEq] at hq
      obtain ⟨hix,-⟩ := hq
      rw [← hix,tokenCall_program30] at program
      exact systemToken program.symm


theorem tokenCall_program31 (c : Ctx30) : (Plan14 c.token c.V).instruction.program_id = c.token := rfl

#print axioms sites31
#print axioms rollover_antecedent31
#print axioms sys_eq31
end AspisRefine.BorrowFix31
end
