import AspisDepositSettle14
import AspisDepositLoadWrite13

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix1
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def Closed14 : Prop :=
  MasterCodecGoal12 ∧ NoteCommitmentGoal12 ∧ DepositLaneGoal12 ∧
  SingleOutputGoal12 ∧ EntryLaneCodecGoal12 ∧ PrepareAppendGoal12 ∧ DigestEncodingGoal12 ∧
  PageImageDecodesGoal13 ∧ RootLocationGoal12

def TokenIndex14 (i : Fin 3) : Fin 8 := if i = 0 then 3 else if i = 1 then 4 else 6

/-- Final list of primitive observations, grouped only by source stage.
The metadata and stack observations are those retained by round 10. -/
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
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize) ∧
  vault.is_native_sol_identity_v1 inputs.master.identity = .ok false

/-- All five source sub-results and every antecedent of the unchanged
round-10 statement, for the same execution. Closed is retained as named pure
targets; the carried-cell and clone projections are adopted rows. -/
theorem whole_relative14
    (pool token loader vaultAuthority : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes laneBytes mint tokenBytes deployment registry authority binding sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (fixed : Fixed10) (programsDifferent : pool ≠ token)
    (unique : Function.Injective (fun i => (raw i).key)) (tokenKey : (raw 7).key = token)
    (nonzero : ∀ bytes ∈ [poolBytes,mint,tokenBytes,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (closed : Closed14) :
    let a := Accounts13 pool token loader raw
    ∃ (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize),
    inputs.master = MasterValue12 poolBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump ∧
    ∀ (cells : PoolCellBytes) (lamports : PoolCellLamports)
      (g : Fin 8 → Guard14) (r : Fin 8 → Release14) (back : Fin 8 → solana_account_info.AccountInfo → Unit),
    AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
    AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
    Obs14 pool token loader vaultAuthority a poolBytes laneBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes
      pageBump vaultBump authorityBump masterImage laneImage pageImage rootBytes inputs cells lamports base g r back →
    let header : history.RootPageHeaderV1 := ⟨(raw 1).key,0#u64,0#u64,2#u16⟩
    let root := WitnessRoot10 pool token a cells lamports base rest (Head14 mint sourceAuthorityBytes)
      (Head14 mint vaultAuthorityBytes) inputs.next_lane_image rootBytes
    pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) OneData10 = .ok (.Ok inputs) ∧
    pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2) inputs.lane inputs.append.root_sequence false =
      .ok (.Ok (.ExistingSamePage header,3#usize,8#usize)) ∧
    pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize false rent = .ok (.Ok (.Spl (Plan14 token a))) ∧
    pair_forest.settle_deposit_transfer_v1 solana pool runtime (EntrySlice10 a) 3#usize (.Spl (Plan14 token a)) = .ok (.Ok (),runtime) ∧
    pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none (.ExistingSamePage header) inputs = .ok (.Ok ()) ∧
    HandlerSuccess10 pool a rent runtime runtime ∧
    HypothesesExceptHandler10 pool token a cells lamports root := by
  dsimp only
  obtain ⟨masterTarget,noteTarget,laneTarget,singleTarget,entryTarget,appendTarget,digestTarget,pageTarget,locationTarget⟩ := closed
  obtain ⟨masterImage,laneImage,inputs,laneHeader,laneTail,amount,indexOne,sequenceOk,canonicalAppend,
    laneCounter,poolBinding,canonicalLane,masterValue,load⟩ :=
    load_relative14 pool token loader raw poolBytes mint tokenBytes deployment registry authority binding
      masterBump laneBump fixed nonzero masterTarget noteTarget laneTarget singleTarget entryTarget appendTarget chunks
  obtain ⟨rootBytes,rootEncode⟩ := digestTarget inputs.append.root canonicalAppend
  obtain ⟨pageImage,select⟩ := select_relative14 pool token loader raw inputs.lane laneBytes fixed
    digestTarget pageTarget locationTarget indexOne canonicalLane
  refine ⟨masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,?_⟩
  intro cells lamports g r back carried cloneRow obs
  let a := Accounts13 pool token loader raw
  have uniqueA : Function.Injective (fun i => (a i).key) := unique
  obtain ⟨obsLoad,obsSelect,obsPlan,obsSettle,obsWrite,lengths,empty,balances,heightSdk,topSdk,notNative⟩ := obs
  have loadOk := load (g 0) (g 1) (r 0) (r 1) obsLoad
  have selectOk := select pageBump (g 2) (r 2) obsSelect
  have sequenceEq : inputs.append.root_sequence = 2#u64 := by apply UScalar.eq_of_val_eq; simpa using sequenceOk
  rw [← sequenceEq] at selectOk
  have masterBytes : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok poolBytes := by
    simpa only [Accounts13,poolBinding] using obsLoad.2.2.1
  have planOk := plan_relative14 pool token loader vaultAuthority raw poolBytes mint tokenBytes sourceAuthorityBytes
    vaultAuthorityBytes vaultBump authorityBump base (fun i => g (TokenIndex14 i)) (fun i => r (TokenIndex14 i))
    inputs fixed unique tokenKey amount (by rw [masterValue]; rfl) (by rw [masterValue]; rfl) masterBytes rent obsPlan
  obtain ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩ := obsPlan
  have settleOk := settle_relative14 pool token vaultAuthority a uniqueA tokenKey fixed cells lamports base runtime
    mint sourceAuthorityBytes vaultAuthorityBytes mctor sctor vctor tokenId back obsSettle
  obtain ⟨borrowP,readP,writeLane,writeRoot,writeFilled⟩ := obsWrite
  have writeOk := write_existing_two12 a inputs ⟨(raw 1).key,0#u64,0#u64,2#u16⟩ rootBytes rfl rootEncode
    (g 1) (g 2) (r 1) (r 2) laneImage pageImage obsLoad.2.2.2.2.1 obsLoad.2.2.2.2.2.1
    borrowP readP writeLane writeRoot writeFilled
  have handler : HandlerSuccess10 pool a rent runtime runtime :=
    handler_of_subresults10 solana pool a OneData10 rent runtime runtime inputs _ 3#usize 8#usize (Plan14 token a)
      loadOk notNative selectOk planOk settleOk (by simpa only [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX] using writeOk)
  have source : SourceSites10 pool a OneData10 inputs ⟨(raw 1).key,0#u64,0#u64,2#u16⟩ (Plan14 token a) (PageAppend12 rootBytes) :=
    ⟨loadOk,selectOk,⟨rent,planOk⟩,page_append_two12 _ _ _ rfl rootEncode⟩
  have chosen := chosen_sites10 pool token a inputs.next_lane_image rootBytes inputs _ _ _ source
  obtain ⟨c4,c3,c6,c5,c7,copy⟩ := obsSettle
  have copyChosen : account_write.invoke_copy_two_v1 (Chosen10 pool token a inputs.next_lane_image rootBytes).1
      (SettlementSlice10 a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 token a cells lamports base (Head14 mint sourceAuthorityBytes),
         VaultCopy10 token a cells lamports base (Head14 mint vaultAuthorityBytes))) := by
    rw [chosen]; exact copy
  have wl : account_write.write_account_data_v1 (a 1) 0#usize 768#usize
      (Array.to_slice (Chosen10 pool token a inputs.next_lane_image rootBytes).2.1) = .ok (.Ok ()) := by
    rw [chosen]; exact writeLane
  have wr : account_write.write_account_data_v1 (a 2)
      (Chosen10 pool token a inputs.next_lane_image rootBytes).2.2.root_start
      (Chosen10 pool token a inputs.next_lane_image rootBytes).2.2.root_end
      (Array.to_slice (Chosen10 pool token a inputs.next_lane_image rootBytes).2.2.root_bytes) = .ok (.Ok ()) := by
    rw [chosen]; exact writeRoot
  have wf : account_write.write_account_data_v1 (a 2)
      (Chosen10 pool token a inputs.next_lane_image rootBytes).2.2.filled_start
      (Chosen10 pool token a inputs.next_lane_image rootBytes).2.2.filled_end
      (Array.to_slice (Chosen10 pool token a inputs.next_lane_image rootBytes).2.2.filled_bytes) = .ok (.Ok ()) := by
    rw [chosen]; exact writeFilled
  have laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 1) = .ok (LaneCounter10 laneHeader laneTail) := by
    rw [← laneCounter]; exact obsLoad.2.2.2.2.2.1
  have whole := one_execution_satisfier_except_handler10 pool token a cells lamports base rest
    (Head14 mint sourceAuthorityBytes) (Head14 mint vaultAuthorityBytes) laneHeader laneTail inputs.next_lane_image rootBytes
    fixed programsDifferent
    (fun s hs => by
      have hl := hs.1
      have hi : s.1 = inputs :=
        core.result.Result.Ok.inj (Result.ok_injective (hl.symm.trans loadOk))
      obtain ⟨r', e⟩ := hs.2.2.1
      rw [hi, plan_deposit_spl_rent_indep _ _ _ _ _ r' rent] at e
      have e2 := e.symm.trans planOk
      have h := pair_forest.DepositTransferPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective e2))
      rw [h]
      show (0#u8 : U8).val ≤ 3
      decide)
    uniqueA (by simp [a,Accounts13]) (by simp [a,Accounts13]) (by simp [a,Accounts13])
    carried cloneRow (g 4) (g 6) (g 1) (r 4) (r 6) (r 1)
    (by simpa [TokenIndex14] using bs) (by simpa [TokenIndex14] using rs)
    (by simpa [TokenIndex14] using bv) (by simpa [TokenIndex14] using rv)
    obsLoad.2.2.2.2.1 laneRead lengths empty balances tokenId heightSdk topSdk
    (back 4) (back 3) (back 6) (back 5) (back 7) c4 c3 c6 c5 c7 copyChosen wl wr wf
  exact ⟨loadOk,selectOk,planOk,settleOk,writeOk,handler,whole.1⟩

#print axioms whole_relative14
end AspisRefine.BorrowFix14
end
