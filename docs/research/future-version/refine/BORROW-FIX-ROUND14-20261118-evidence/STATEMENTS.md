# Round 14 complete source statements

Each block is the exact new source, including definitions, full theorem statements and proofs. Line numbers refer to that source. These are relative source-helper and finite assignment results, not a Layer 1 proof.

## AspisDepositConsistency14.lean

Source: `lean/refine/AspisDepositConsistency14.lean`; source_sha256 `02c83d8bb2b87f9a567592c8fa10ed966a79e35eaf56fa7a1f21d633dbee3f97`.

```lean
import AspisDepositExecution14
import AspisDepositObservationCheck13

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

/-- Separately named return premise, not part of the adopted byte predicate.
It supplies key representations before Obs is assumed. -/
def PubkeyBytesTotality14 : Prop :=
  ∀ key : solana_pubkey.Pubkey, ∃ bytes : Array U8 32#usize,
    solana_pubkey.Pubkey.to_bytes key = .ok bytes

def Assignments14 {I A B : Type} (sites : List I) (args : I → A) (results : I → B) : List (A × B) :=
  sites.map (fun i => (args i,results i))

theorem assignments_functional14 {I A B : Type} (sites : List I) (args : I → A) (results : I → B)
    (unique : Function.Injective args) : Functional13 (Assignments14 sites args results) := by
  intro x y hx hy equal
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact congrArg results (unique equal)

theorem assignments_of_implication14 {I A B : Type} (sites : List I) (args : I → A) (results : I → B)
    (compatible : ∀ i j, args i = args j → results i = results j) :
    Functional13 (Assignments14 sites args results) := by
  intro x y hx hy equal
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact compatible i j equal

/-- The finite key check includes inverse constructors and as_ref, so it
checks the cross-call byte row as well as each external's functionality. -/
def KeyAssignments14 (keys : Fin 7 → solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize) : Prop :=
  Functional13 (Assignments14 [0,0,1,2,3,3,4,4,5,5,6] keys (fun i => Result.ok (bytes i))) ∧
  Functional13 (Assignments14 [0,1,2,3,3,3,3,4,4,5,5,6,6,6,6,6,6,6,6,6,6]
    bytes (fun i => Result.ok (keys i))) ∧
  Functional13 (Assignments14 [0,0,0,1] keys (fun i => Result.ok (Array.to_slice (bytes i)))) ∧
  (∀ i j, bytes i = bytes j → keys i = keys j)

/-- No Obs hypothesis occurs here. Representations are selected from the
separately named return premise; inverse compatibility uses the adopted row. -/
theorem key_assignments_from_totality14
    (row : AspisContracts.SdkTypeModels.poolPubkeyBytes) (total : PubkeyBytesTotality14)
    (keys : Fin 7 → solana_pubkey.Pubkey) :
    ∃ bytes : Fin 7 → Array U8 32#usize,
      (∀ i, solana_pubkey.Pubkey.to_bytes (keys i) = .ok (bytes i)) ∧
      KeyAssignments14 keys bytes := by
  choose bytes returned using fun i => total (keys i)
  have byteSame : ∀ i j, keys i = keys j → bytes i = bytes j := by
    intro i j equal
    exact Result.ok_injective ((returned i).symm.trans (equal ▸ returned j))
  have keySame : ∀ i j, bytes i = bytes j → keys i = keys j := by
    intro i j equal
    exact key_bytes_injective14 row (keys i) (keys j) (bytes i) (returned i) (by rw [equal]; exact returned j)
  refine ⟨bytes,returned,?_,?_,?_,keySame⟩
  · exact assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h))
  · exact assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (keySame i j h))
  · exact assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h))

/-- Independent own-cell interpretation for every supplied data handle. -/
def Cells14 (a : Fin 8 → solana_account_info.AccountInfo) (images : Fin 8 → Slice U8) : PoolCellBytes :=
  fun cell => if h : ∃ i, (a i).data = cell then images (Classical.choose h) else Slice.from [] (by simp)

theorem cells_at14 (a : Fin 8 → solana_account_info.AccountInfo) (images : Fin 8 → Slice U8)
    (separate : Function.Injective (fun i => (a i).data)) (i : Fin 8) :
    Cells14 a images (a i).data = images i := by
  unfold Cells14
  split
  next h => rw [separate (Classical.choose_spec h)]
  next h => exact False.elim (h ⟨i,rfl⟩)

/-- The exact repeated borrow and dereference sites of the final Obs.
The two lane loads and the final length read use one whole borrow result. -/
def BorrowSites14 : List (Fin 8) := [0,1,1,1,2,2,3,4,6]

def BorrowAssignments14 (a : Fin 8 → solana_account_info.AccountInfo)
    (images : Fin 8 → Slice U8) (g : Fin 8 → Guard14) (r : Fin 8 → Release14) : Prop :=
  Functional13 (Assignments14 BorrowSites14 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 BorrowSites14 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 BorrowSites14 (fun i => (a i).data) images) ∧
  (∀ i ∈ BorrowSites14, images i = Cells14 a images (a i).data)

theorem borrow_assignments14 (a : Fin 8 → solana_account_info.AccountInfo)
    (images : Fin 8 → Slice U8) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (keys : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (cells : Function.Injective (fun i => (a i).data)) :
    BorrowAssignments14 a images g r := by
  have infos : Function.Injective a := fun _ _ h => keys (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ cells,fun i _ => (cells_at14 a images cells i).symm⟩

/-- Distinct account keys alone do not specify ownership of opaque handles.
The named supplied-handle domain entails the master/lane separation. -/
theorem master_lane_handles14 (a : Fin 8 → solana_account_info.AccountInfo)
    (separate : Function.Injective (fun i => (a i).data)) : (a 0).data ≠ (a 1).data := by
  intro equal
  have bad := congrArg Fin.val (separate equal)
  norm_num at bad

#print axioms assignments_functional14
#print axioms assignments_of_implication14
#print axioms key_assignments_from_totality14
#print axioms cells_at14
#print axioms borrow_assignments14
#print axioms master_lane_handles14
end AspisRefine.BorrowFix14
end
```

## AspisDepositExecution14.lean

Source: `lean/refine/AspisDepositExecution14.lean`; source_sha256 `27423566c07d0ac712520dd79e908fb08bc49dbad18c725ea7ea08f39a29e201`.

```lean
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
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize)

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
    pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2) inputs.lane inputs.append.root_sequence =
      .ok (.Ok (.ExistingSamePage header,3#usize,8#usize)) ∧
    pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize = .ok (.Ok (Plan14 token a)) ∧
    pair_forest.settle_deposit_transfer_v1 solana runtime (EntrySlice10 a) 3#usize (Plan14 token a) = .ok (.Ok (),runtime) ∧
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
  obtain ⟨obsLoad,obsSelect,obsPlan,obsSettle,obsWrite,lengths,empty,balances,heightSdk,topSdk⟩ := obs
  have loadOk := load (g 0) (g 1) (r 0) (r 1) obsLoad
  have selectOk := select pageBump (g 2) (r 2) obsSelect
  have sequenceEq : inputs.append.root_sequence = 2#u64 := by apply UScalar.eq_of_val_eq; simpa using sequenceOk
  rw [← sequenceEq] at selectOk
  have masterBytes : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok poolBytes := by
    simpa only [Accounts13,poolBinding] using obsLoad.2.2.1
  have planOk := plan_relative14 pool token loader vaultAuthority raw poolBytes mint tokenBytes sourceAuthorityBytes
    vaultAuthorityBytes vaultBump authorityBump base (fun i => g (TokenIndex14 i)) (fun i => r (TokenIndex14 i))
    inputs fixed unique tokenKey amount (by rw [masterValue]; rfl) (by rw [masterValue]; rfl) masterBytes obsPlan
  obtain ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩ := obsPlan
  have settleOk := settle_relative14 token vaultAuthority a uniqueA tokenKey fixed cells lamports base runtime
    mint sourceAuthorityBytes vaultAuthorityBytes mctor sctor vctor tokenId back obsSettle
  obtain ⟨borrowP,readP,writeLane,writeRoot,writeFilled⟩ := obsWrite
  have writeOk := write_existing_two12 a inputs ⟨(raw 1).key,0#u64,0#u64,2#u16⟩ rootBytes rfl rootEncode
    (g 1) (g 2) (r 1) (r 2) laneImage pageImage obsLoad.2.2.2.2.1 obsLoad.2.2.2.2.2.1
    borrowP readP writeLane writeRoot writeFilled
  have handler : HandlerSuccess10 pool a rent runtime runtime :=
    handler_of_subresults10 solana pool a OneData10 rent runtime runtime inputs _ 3#usize 8#usize (Plan14 token a)
      loadOk selectOk planOk settleOk (by simpa only [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX] using writeOk)
  have source : SourceSites10 pool a OneData10 inputs ⟨(raw 1).key,0#u64,0#u64,2#u16⟩ (Plan14 token a) (PageAppend12 rootBytes) :=
    ⟨loadOk,selectOk,planOk,page_append_two12 _ _ _ rfl rootEncode⟩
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
    fixed programsDifferent uniqueA (by simp [a,Accounts13]) (by simp [a,Accounts13]) (by simp [a,Accounts13])
    carried cloneRow (g 4) (g 6) (g 1) (r 4) (r 6) (r 1)
    (by simpa [TokenIndex14] using bs) (by simpa [TokenIndex14] using rs)
    (by simpa [TokenIndex14] using bv) (by simpa [TokenIndex14] using rv)
    obsLoad.2.2.2.2.1 laneRead lengths empty balances tokenId heightSdk topSdk
    (back 4) (back 3) (back 6) (back 5) (back 7) c4 c3 c6 c5 c7 copyChosen wl wr wf
  exact ⟨loadOk,selectOk,planOk,settleOk,writeOk,handler,whole.1⟩

#print axioms whole_relative14
end AspisRefine.BorrowFix14
end
```

## AspisDepositLoad14.lean

Source: `lean/refine/AspisDepositLoad14.lean`; source_sha256 `87a6e09952e0d20051337100b9239d0dd1be0192bd6864c4752021d347aedb9d`.

```lean
import AspisDepositRequestOne14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

/-- Load with the first root canonicality and master provenance exposed.
The five redundant round-13 premises are discharged by Fixed10. -/
theorem load_relative14
    (pool token loader : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump : U8) (fixed : Fixed10)
    (nonzero : ∀ bytes ∈ [poolBytes,mint,tokenBytes,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (masterTarget : MasterCodecGoal12)
    (noteTarget : NoteCommitmentGoal12) (laneTarget : DepositLaneGoal12)
    (singleTarget13 : SingleOutputGoal12) (entryTarget : EntryLaneCodecGoal12) (appendTarget : PrepareAppendGoal12)
    (chunksTotality13 : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts13 pool token loader raw
    ∃ (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (laneHeader : Array U8 88#usize) (laneTail : Array U8 672#usize),
      inputs.amount = 1#u32 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
      inputs.append.root_sequence.val = 2 ∧ CanonicalWords11 inputs.append.root ∧
      Array.to_slice laneImage = LaneCounter10 laneHeader laneTail ∧
      inputs.master.identity.pool = poolBytes ∧
      CanonicalWords11 inputs.lane.tree.root ∧
      inputs.master = MasterValue12 poolBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump ∧
      ∀ (gM gL : core.cell.Ref (Slice U8))
        (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit),
      ObsLoad13 pool a inputs.master inputs.lane masterImage laneImage gM gL rM rL →
      pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) OneData10 = .ok (.Ok inputs) := by
  obtain ⟨sliceComparisonTotality13,pubkeyEqTotality13,isOkAndTotality13,optionResultTotality13,asRefTotality13⟩ := five_premises_from_fixed14 fixed
  dsimp only
  have rows : Fixed10 := ⟨pubkeyEqTotality13,fixed.2.1,fixed.2.2.1,fixed.2.2.2.1,
    sliceComparisonTotality13,isOkAndTotality13,fixed.2.2.2.2.2.2.1,
    optionResultTotality13,asRefTotality13,fixed.2.2.2.2.2.2.2.2.2.1,
    fixed.2.2.2.2.2.2.2.2.2.2⟩
  let a := Accounts13 pool token loader raw
  let master := MasterValue12 poolBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump
  obtain ⟨requestBytes,request,requestEncode,requestLength,requestDecode,ownerEq,saltEq,amountEq⟩ :=
    request_one14 sliceComparisonTotality13
  have requestSame := Result.ok_injective (requestEncode.symm.trans request_wire13)
  subst requestBytes
  obtain ⟨masterImage,masterEncode,masterDecode⟩ := masterTarget sliceComparisonTotality13
    poolBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump nonzero (by decide)
  obtain ⟨commitment,commitmentOk,canonical⟩ := noteTarget chunksTotality13
    ZeroDigest11 ZeroDigest11 (1#u32) (1#u32) zero_canonical11 zero_canonical11 (by decide) (by decide)
  obtain ⟨laneId,laneOk,laneRange⟩ := laneTarget commitment canonical
  have nonzeroPool := nonzero poolBytes (by simp)
  obtain ⟨empty,tree,firstAppend,laneImage,emptyOk,firstOk,indexOne,rootCanonical,
    frontierCanonical,frontierShape,laneEncode,laneDecode,laneHeader,laneTail,laneCounter⟩ :=
    entryTarget sliceComparisonTotality13 poolBytes laneId laneBump ZeroDigest11 nonzeroPool laneRange zero_canonical11
  obtain ⟨leaf,singleOk,digest,digestOk,digestCanonical⟩ :=
    singleTarget13 commitment canonical
  obtain ⟨empty',emptyOk',prepare⟩ := appendTarget poolBytes laneId laneBump tree.next_leaf_index
    tree.root digest tree.frontier nonzeroPool laneRange (by rw [indexOne]; decide) digestCanonical frontierCanonical
  have equalEmpty := Result.ok_injective (emptyOk'.symm.trans emptyOk)
  subst empty'
  obtain ⟨append,nextImage,appendOk,leafIndex,sequenceOk,nextCanonical⟩ := prepare frontierShape
  let inputs : pair_forest.DepositInputsV1 := ⟨1#u32,master,⟨laneBump,poolBytes,laneId,tree⟩,append,nextImage⟩
  refine ⟨masterImage,laneImage,inputs,laneHeader,laneTail,rfl,indexOne,?_,nextCanonical,laneCounter,rfl,rootCanonical,rfl,?_⟩
  · simpa only [indexOne,UScalar.ofNatCore_val_eq] using sequenceOk
  intro gM gL rM rL obs
  obtain ⟨borrowM,readM,keyBytes,pdaM,borrowL,readL,pdaL⟩ := obs
  have normalizedMaster : MasterInfo12 (a 0) pool = a 0 := by simp [a,Accounts13,MasterInfo12]
  have masterOk := terminal_master_from_image12 pool (a 0) master masterImage rows gM rM
    (by simpa only [normalizedMaster] using borrowM) readM masterDecode keyBytes pdaM
  rw [normalizedMaster] at masterOk
  have laneDecoded := lane_boundary13 pool (a 0).key (a 1) poolBytes laneId laneBump tree empty laneImage rows sliceComparisonTotality13 pubkeyEqTotality13 isOkAndTotality13 optionResultTotality13 asRefTotality13 laneRange
    (by simp [a,Accounts13]) (by simp [a,Accounts13]) (by simp [a,Accounts13]) (by simp [a,Accounts13])
    gL rL borrowL readL emptyOk laneDecode keyBytes pdaL
  dsimp only [a] at masterOk laneDecoded
  have mask := initialized13 laneId laneRange
  have shiftNonzero : U8.wrapping_shl (1#u8) (core.convert.num.FromU32U8.from laneId) ≠ 0#u8 := by simpa using mask
  have capacity : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY = .ok (1048576#u64) := by
    simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH,
      HShiftLeft.hShiftLeft,UScalar.shiftLeft_UScalar,UScalar.shiftLeft,
      UScalar.ofNatCore_val_eq,UScalarTy.U64_numBits_eq,Nat.reduceLT,ite_true]
    congr 1
  have andThen := optionResultTotality13.2.2
  unfold pair_forest.load_deposit_inputs_v1
  simp [EntrySlice10,Slice.len,Slice.index_usize,requestDecode,
    pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX,
    pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX,masterOk,ownerEq,saltEq,amountEq,
    master,MasterValue12,commitmentOk,laneOk,shiftNonzero,laneDecoded,indexOne,capacity,
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,singleOk,andThen,digestOk,
    pair_forest.load_deposit_inputs_v1.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairLeafWitnessV1ResultArrayM318PoolV1PairLeafErrorV1,
    pair_forest.load_deposit_inputs_v1.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairLeafWitnessV1ResultArrayM318PoolV1PairLeafErrorV1.call_once,
    appendOk,inputs,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms load_relative14
end AspisRefine.BorrowFix14
end
```

## AspisDepositObsConsistent14.lean

Source: `lean/refine/AspisDepositObsConsistent14.lean`; source_sha256 `b2e7e809b102109de32c6d3c90bdce18638fa093df09c38073d89d6cbf082dc4`.

```lean
import AspisDepositPdaConsistency14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

theorem functional_singleton14 {A B : Type} (x : A) (v : B) : Functional13 [(x,v)] := by
  intro p q hp hq _
  simp only [List.mem_singleton] at hp hq
  subst p; subst q; rfl

/-- The remaining externals, with complete argument tuples. Each SDK
constant is its own singleton list. All three write observations return the
same Unit result; aliasing their arguments cannot require different results. -/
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

theorem other_assignments14 (token loader : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (images : Fin 8 → Slice U8)
    (lamports : PoolCellLamports) (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1)
    (unique : Function.Injective (fun i => (a i).key)) :
    OtherAssignments14 token loader a images lamports back inputs rootBytes sourceCopy vaultCopy := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,functional_singleton14 _ _,
    assignments_of_implication14 _ _ _ (fun _ _ _ => rfl),
    assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,
    assignments_functional14 _ _ _ infos,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,fun _ _ => rfl⟩

/-- Key-role order: master, lane, Token, mint, source authority, vault
PDA authority, and the zero-key constructor used at out-of-count indices. -/
def KeyRoles14 (token authority zero : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (i : Fin 7) : solana_pubkey.Pubkey :=
  if i = 0 then (a 0).key else if i = 1 then (a 1).key else if i = 2 then token
  else if i = 3 then (a 3).key else if i = 4 then (a 5).key else if i = 5 then authority else zero

/-- Final finite check. It contains no observation equation about an opaque
external. The lists include the inverse byte and find/create implications of
adopted rows, as well as every external explicitly appearing in Obs14. -/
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

/-- Independently selects a compatible key table before Obs, then checks
all remaining tables for arbitrary closed-computation outputs. Data handles
and Ref guards have an explicitly named no-alias supplied domain. -/
theorem obs_consistent13 (pool token loader authority : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (fixed : Fixed10) (total : PubkeyBytesTotality14) :
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize),
      solana_pubkey.Pubkey.new_from_array (Array.repeat 32#usize (0#u8)) = .ok zero ∧
      bytes 6 = Array.repeat 32#usize (0#u8) ∧
      (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token authority zero a i) = .ok (bytes i)) ∧
      ∀ (images : Fin 8 → Slice U8) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
        (lamports : PoolCellLamports) (back : Fin 8 → solana_account_info.AccountInfo → Unit)
        (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize)
        (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab : U8),
      Function.Injective (fun i => (a i).key) → Function.Injective g →
      Function.Injective (fun i => (a i).data) →
      ObsConsistent13 pool token loader authority zero a bytes images g r lamports back inputs rootBytes sourceCopy vaultCopy p v ab := by
  obtain ⟨zero,zeroCtor,zeroBytes⟩ := fixed.2.1.2 (Array.repeat 32#usize (0#u8))
  obtain ⟨bytes,returned,checked⟩ := key_assignments_from_totality14 fixed.2.1 total (KeyRoles14 token authority zero a)
  have last : bytes 6 = Array.repeat 32#usize (0#u8) := by
    have h := returned 6
    simp only [KeyRoles14] at h
    exact Result.ok_injective (h.symm.trans zeroBytes)
  refine ⟨zero,bytes,zeroCtor,last,returned,?_⟩
  intro images g r lamports back inputs rootBytes sourceCopy vaultCopy p v ab unique guards cells
  exact ⟨borrow_assignments14 a images g r unique guards cells,checked,
    pda_assignments14 pool authority a inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
      inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab,
    other_assignments14 token loader a images lamports back inputs rootBytes sourceCopy vaultCopy unique⟩

#print axioms functional_singleton14
#print axioms other_assignments14
#print axioms obs_consistent13
end AspisRefine.BorrowFix14
end
```

## AspisDepositPdaConsistency14.lean

Source: `lean/refine/AspisDepositPdaConsistency14.lean`; source_sha256 `68a97b0f69ac22d5f6f7030670c7b976196b081f453c68497dd36b50e2defe8b`.

```lean
import AspisDepositConsistency14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

def PageCreate14 (lane : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    Array.to_slice lane,Array.to_slice (core.num.U64.to_le_bytes (0#u64)),
    Array.to_slice (Array.make 1#usize [bump])])

def VaultCreate14 (seed : Slice U8) (poolBytes : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [seed,Array.to_slice poolBytes,Array.to_slice (Array.make 1#usize [bump])])

def CreateSeeds14 (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane : U8)
    (m l p v a : U8) (i : Fin 5) : Slice (Slice U8) :=
  if i = 0 then MasterSeeds12 mint m
  else if i = 1 then LaneSeeds13 laneMaster lane l
  else if i = 2 then PageCreate14 laneBytes p
  else if i = 3 then VaultCreate14 vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED poolBytes v
  else VaultCreate14 vault.POOL_V1_VAULT_AUTHORITY_SEED poolBytes a

def FindSeeds14 (poolBytes laneBytes : Array U8 32#usize) (i : Fin 3) : Slice (Slice U8) :=
  if i = 0 then PageSeeds13 laneBytes
  else if i = 1 then VaultSeeds14 vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED poolBytes
  else VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED poolBytes

def FindBump14 (p v a : U8) (i : Fin 3) : U8 := if i = 0 then p else if i = 1 then v else a

def FindKey14 (accounts : Fin 8 → solana_account_info.AccountInfo) (authority : solana_pubkey.Pubkey)
    (i : Fin 3) : solana_pubkey.Pubkey := if i = 0 then (accounts 2).key else if i = 1 then (accounts 6).key else authority

def CreateKey14 (accounts : Fin 8 → solana_account_info.AccountInfo) (authority : solana_pubkey.Pubkey)
    (i : Fin 5) : solana_pubkey.Pubkey :=
  if i = 0 then (accounts 0).key else if i = 1 then (accounts 1).key
  else if i = 2 then (accounts 2).key else if i = 3 then (accounts 6).key else authority

def FindCreateIndex14 (i : Fin 3) : Fin 5 := ⟨i.val + 2,by omega⟩

/-- Every CREATE family has a different literal first seed. In particular
lane/vault seeds of equal length are distinguished by their byte contents. -/
theorem create_seeds_injective14 (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane : U8)
    (m l p v a : U8) : Function.Injective (CreateSeeds14 mint laneMaster poolBytes laneBytes lane m l p v a) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [CreateSeeds14,MasterSeeds12,LaneSeeds13,PageCreate14,VaultCreate14,
    pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,vault.POOL_V1_VAULT_AUTHORITY_SEED,
    Array.to_slice,Array.make_val] at heads

theorem find_seeds_injective14 (poolBytes laneBytes : Array U8 32#usize) :
    Function.Injective (FindSeeds14 poolBytes laneBytes) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [FindSeeds14,PageSeeds13,VaultSeeds14,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,vault.POOL_V1_VAULT_AUTHORITY_SEED,
    Array.to_slice,Array.make_val] at heads

/-- The three row-implied CREATE assignments have the exact extended seed
lists and the same required key as the FIND observations that require them. -/
theorem find_create_alignment14 (accounts : Fin 8 → solana_account_info.AccountInfo)
    (authority : solana_pubkey.Pubkey) (mint laneMaster poolBytes laneBytes : Array U8 32#usize)
    (lane m l p v a : U8) (i : Fin 3) :
    (CreateSeeds14 mint laneMaster poolBytes laneBytes lane m l p v a (FindCreateIndex14 i)).val =
      (FindSeeds14 poolBytes laneBytes i).val ++
        [Array.to_slice (Array.make 1#usize [FindBump14 p v a i])] ∧
    CreateKey14 accounts authority (FindCreateIndex14 i) = FindKey14 accounts authority i := by
  fin_cases i <;> simp [CreateSeeds14,FindSeeds14,FindCreateIndex14,FindBump14,CreateKey14,FindKey14,
    PageCreate14,PageSeeds13,VaultCreate14,VaultSeeds14,Array.to_slice,Array.make_val]

def PdaAssignments14 (pool authority : solana_pubkey.Pubkey) (accounts : Fin 8 → solana_account_info.AccountInfo)
    (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane m l p v a : U8) : Prop :=
  Functional13 (Assignments14 [0,1,2] (fun i => (FindSeeds14 poolBytes laneBytes i,pool))
    (fun i => Result.ok (FindKey14 accounts authority i,FindBump14 p v a i))) ∧
  Functional13 (Assignments14 [0,1,2,3,4] (fun i => (CreateSeeds14 mint laneMaster poolBytes laneBytes lane m l p v a i,pool))
    (fun i => Result.ok (core.result.Result.Ok (CreateKey14 accounts authority i) :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  ∀ i : Fin 3,
    (CreateSeeds14 mint laneMaster poolBytes laneBytes lane m l p v a (FindCreateIndex14 i)).val =
      (FindSeeds14 poolBytes laneBytes i).val ++ [Array.to_slice (Array.make 1#usize [FindBump14 p v a i])] ∧
    CreateKey14 accounts authority (FindCreateIndex14 i) = FindKey14 accounts authority i

theorem pda_assignments14 (pool authority : solana_pubkey.Pubkey) (accounts : Fin 8 → solana_account_info.AccountInfo)
    (mint laneMaster poolBytes laneBytes : Array U8 32#usize) (lane m l p v a : U8) :
    PdaAssignments14 pool authority accounts mint laneMaster poolBytes laneBytes lane m l p v a := by
  refine ⟨assignments_functional14 _ _ _ ?_,assignments_functional14 _ _ _ ?_,find_create_alignment14 accounts authority mint laneMaster poolBytes laneBytes lane m l p v a⟩
  · intro i j equal
    exact find_seeds_injective14 poolBytes laneBytes (congrArg Prod.fst equal)
  · intro i j equal
    exact create_seeds_injective14 mint laneMaster poolBytes laneBytes lane m l p v a (congrArg Prod.fst equal)

#print axioms create_seeds_injective14
#print axioms find_seeds_injective14
#print axioms find_create_alignment14
#print axioms pda_assignments14
end AspisRefine.BorrowFix14
end
```

## AspisDepositPlan14.lean

Source: `lean/refine/AspisDepositPlan14.lean`; source_sha256 `c46c6682247619dac77d209ff4996204b5ae0fdbfd6222278f6cc7f38c2d3e56`.

```lean
import AspisDepositTokenImages14
import AspisDepositUnique14

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

abbrev Guard14 := core.cell.Ref (Slice U8)
abbrev Release14 := core.result.Result Guard14 solana_program_error.ProgramError → Unit

def VaultSeeds14 (seed : Slice U8) (poolBytes : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 2#usize [seed,Array.to_slice poolBytes])

def Plan14 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) :
    vault.LegacyDepositTransferPlanV1 :=
  { instruction := transferOne2 token (a 4).key (a 3).key (a 6).key (a 5).key
    source := (a 4).key, mint := (a 3).key, vault := (a 6).key, authority := (a 5).key
    amount := 1#u64, source_before := 1#u64, source_after := 0#u64
    vault_before := 0#u64, vault_after := 1#u64, decimals := 0#u8 }

def ObsPlan14 (pool token loader vaultAuthority : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (vaultBump authorityBump : U8) (base : account_write.AccountCopyV1)
    (g : Fin 3 → Guard14) (r : Fin 3 → Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 3) = .ok (.Ok (g 0),r 0) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 0) = .ok (Array.to_slice MintImage14) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok (g 1),r 1) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 1) =
    .ok (TokenImage10 base token (Head14 mint sourceAuthorityBytes) (1#u8)).copied_data.deref ∧
  solana_account_info.AccountInfo.try_borrow_data (a 6) = .ok (.Ok (g 2),r 2) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 2) =
    .ok (TokenImage10 base token (Head14 mint vaultAuthorityBytes) (0#u8)).copied_data.deref ∧
  solana_pubkey.Pubkey.to_bytes token = .ok tokenBytes ∧
  solana_pubkey.Pubkey.new_from_array mint = .ok (a 3).key ∧
  solana_pubkey.Pubkey.new_from_array sourceAuthorityBytes = .ok (a 5).key ∧
  solana_pubkey.Pubkey.new_from_array vaultAuthorityBytes = .ok vaultAuthority ∧
  solana_pubkey.Pubkey.find_program_address (VaultSeeds14 vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED poolBytes) pool =
    .ok ((a 6).key,vaultBump) ∧
  solana_pubkey.Pubkey.find_program_address (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED poolBytes) pool =
    .ok (vaultAuthority,authorityBump) ∧
  solana_sdk_ids.bpf_loader.id = .ok loader ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token

theorem clone_bytes14 (bytes : List U8) :
    List.clone (liftFun1 core.clone.impls.CloneU8.clone) bytes = .ok ⟨bytes,rfl⟩ := by
  have hc := List.clone_spec (clone := core.clone.CloneU8.clone) (l := bytes) (by intro x hx; rfl)
  cases h : List.clone (liftFun1 core.clone.impls.CloneU8.clone) bytes with
  | ret out =>
    simp only [h,WP.spec_ok] at hc
    congr 1
    exact Subtype.ext hc.1
  | vis e k => simp [h] at hc
  | div => simp [h] at hc

/-- The transfer plan is derived from primitive observations and parsed
images, with all eight account keys checked by the actual source scan. -/
theorem plan_relative14
    (pool token loader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (vaultBump authorityBump : U8) (base : account_write.AccountCopyV1)
    (g : Fin 3 → Guard14) (r : Fin 3 → Release14)
    (inputs : pair_forest.DepositInputsV1) (fixed : Fixed10)
    (unique : Function.Injective (fun i => (raw i).key))
    (tokenKey : (raw 7).key = token)
    (amount : inputs.amount = 1#u32)
    (mintBinding : inputs.master.identity.asset_mint = mint)
    (tokenBinding : inputs.master.identity.token_program = tokenBytes)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok poolBytes)
    (obs : ObsPlan14 pool token loader vaultAuthority (Accounts13 pool token loader raw)
      poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes vaultBump authorityBump base g r) :
    let a := Accounts13 pool token loader raw
    pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize = .ok (.Ok (Plan14 token a)) := by
  dsimp only
  let a := Accounts13 pool token loader raw
  have uniqueA : Function.Injective (fun i => (a i).key) := unique
  obtain ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩ := obs
  have eqRow := fixed.1
  have metaRow := fixed.2.2.1
  have asRef := fixed.2.2.2.2.2.2.2.2.1 (raw 0).key poolBytes masterBytes
  have vs : vault.pool_v1_vault_token_account_address pool (raw 0).key = .ok ((raw 6).key,vaultBump) := by
    simpa [vault.pool_v1_vault_token_account_address,asRef,VaultSeeds14,Accounts13,lift,bind_tc_eq] using vfind
  have va : vault.pool_v1_vault_authority_address pool (raw 0).key = .ok (vaultAuthority,authorityBump) := by
    simpa [vault.pool_v1_vault_authority_address,asRef,VaultSeeds14,Accounts13,lift,bind_tc_eq] using afind
  have sourceParse := token_parses14 base token (a 3).key (a 5).key mint sourceAuthorityBytes (1#u8) mctor sctor
  have vaultParse := token_parses14 base token (a 3).key vaultAuthority mint vaultAuthorityBytes (0#u8) mctor vctor
  have scan := unique_eight14 a uniqueA fixed.1 fixed.2.1
  have five := exact_five10 a uniqueA fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  have count : pair_forest.require_exact_account_count (EntrySlice10 a) (8#usize) = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,EntrySlice10,Slice.len]
  have programOk : processor.require_token_program_account (a 7) = .ok (.Ok ()) := by
    simp [processor.require_token_program_account,processor.supported_program_loader,
      a,Accounts13,tokenKey,tokenId,loaderId,eqRow,core.cmp.impls.PartialEqShared.ne,
      core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,lift,bind_tc_eq]
  have tokenAt : Slice.index_usize (TokenSlice10 a) (4#usize) = .ok (a 7) := by
    simp [TokenSlice10,Slice.index_usize]
  have masterAt : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok (a 0) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX]
  change pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs (3#usize) (8#usize) = _
  unfold pair_forest.plan_deposit_transfer_v1
  simp only [count,scan,try_ok10,bind_ok,uncurry_apply_pair,lift,token_end10,token_suffix10,tokenAt,masterAt,programOk]
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1
  rw [five]
  simp only [bind_ok,uncurry_apply_pair,Array.index_usize,Array.make_val]
  simp [a,Accounts13] at bm bs bv mctor sctor sourceParse vaultParse
  have d0 : core.num.U64.from_le_bytes (AmountArray10 (0#u8)) = 0#u64 := by rfl
  have d1 : core.num.U64.from_le_bytes (AmountArray10 (1#u8)) = 1#u64 := by rfl
  have sub : U64.checked_sub (1#u64) (1#u64) = some (0#u64) := by decide
  have add : U64.checked_add (0#u64) (1#u64) = some (1#u64) := by decide
  have b1 : 1 ≤ Usize.max := by scalar_tac
  have b9 : 9 ≤ Usize.max := by scalar_tac
  have b10 : 10 ≤ Usize.max := by scalar_tac
  simp [mintBinding,tokenBinding,amount,tbytes,mctor,tokenId,tokenKey,eqRow,a,Accounts13,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,byte_zip_self12,
    vault.require_token_owned_account,bm,rm,bs,rs,bv,rv,mint_parses14,sourceParse,vaultParse,vs,va,
    core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,
    Plan14,metaRow.1,metaRow.2,lift,bind_tc_eq]
  rw [d0,d1,promote_one10,sub,add]
  simp only [lift,bind_ok]
  rw [encoded_one10]
  simp [vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT,AmountArray10,
    transferOne2,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.push,alloc.vec.Vec.extend_from_slice,
    alloc.vec.Vec.from,alloc.vec.Vec.from_val,alloc.vec.Vec.val,alloc.slice.Slice.into_vec,
    clone_bytes14,Array.to_slice,Array.make_val,Slice.from_val,b1,b9,b10,U32.max,U32.numBits,lift,bind_tc_eq]

#print axioms clone_bytes14
#print axioms plan_relative14
end AspisRefine.BorrowFix14
end
```

## AspisDepositRelativeWitness14.lean

Source: `lean/refine/AspisDepositRelativeWitness14.lean`; source_sha256 `4aeda7cce629e64bdb554a91245adbb00f423efa7c23b6f32b26084578e22b85`.

```lean
import AspisDepositObsConsistent14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

/-- Key-domain form of the nonzero master/mint/Token identity bindings.
No key is assumed to have a successful SDK call in this domain condition. -/
def NonzeroKeyDomain14 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) : Prop :=
  ∀ zero, solana_pubkey.Pubkey.new_from_array (Array.repeat 32#usize (0#u8)) = .ok zero →
    (a 0).key ≠ zero ∧ (a 3).key ≠ zero ∧ token ≠ zero

def EntryImages14 (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 7 → Array U8 32#usize) (masterImage : Array U8 384#usize)
    (laneImage : Array U8 768#usize) (pageImage : Array U8 8256#usize) (i : Fin 8) : Slice U8 :=
  if i = 0 then Array.to_slice masterImage else if i = 1 then Array.to_slice laneImage
  else if i = 2 then Array.to_slice pageImage else if i = 3 then Array.to_slice MintImage14
  else if i = 4 then (TokenImage10 base token (Head14 (bytes 3) (bytes 4)) (1#u8)).copied_data.deref
  else if i = 6 then (TokenImage10 base token (Head14 (bytes 3) (bytes 5)) (0#u8)).copied_data.deref
  else Slice.from [] (by simp)

/-- ONE common relative witness and its independent final finite check.
The key representations are selected before the computation targets or Obs
are used. All hash-dependent bytes are obtained from Closed's existentials.
The new key-return premise is explicitly separate from the adopted rows.
The request instance is proved at amount one; the false universal request
codec target is not a member of Closed14. -/
theorem relative_whole_and_consistent14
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
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) (closed : Closed14) :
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
     HandlerSuccess10 pool a rent runtime runtime ∧ HypothesesExceptHandler10 pool token a cells lamports root) := by
  dsimp only
  let a := Accounts13 pool token loader raw
  have uniqueA : Function.Injective (fun i => (a i).key) := unique
  have handlesA : Function.Injective (fun i => (a i).data) := dataHandlesDistinct14
  obtain ⟨zero,bytes,zeroCtor,zeroBytes,returned,checked⟩ := obs_consistent13 pool token loader vaultAuthority a fixed keyReturnTotality14
  have nzkey := nonzeroKeys zero zeroCtor
  have nz : ∀ i : Fin 7, KeyRoles14 token vaultAuthority zero a i ≠ zero →
      (bytes i).val ≠ List.replicate 32 (0#u8) := by
    intro i different equal
    have arrayEqual : bytes i = Array.repeat 32#usize (0#u8) := by
      apply Aeneas.Std.Array.ext
      simpa [Array.repeat] using equal
    have ctor := fixed.2.1.1 _ _ (returned i)
    rw [arrayEqual] at ctor
    exact different (Result.ok_injective (ctor.symm.trans zeroCtor))
  have nzM := nz 0 (by simpa [KeyRoles14,a,Accounts13] using nzkey.1)
  have nzT := nz 2 (by simpa [KeyRoles14] using nzkey.2.2)
  have nzMint := nz 3 (by simpa [KeyRoles14,a,Accounts13] using nzkey.2.1)
  have nonzero : ∀ b ∈ [bytes 0,bytes 3,bytes 2,deployment,registry,authority,binding],
      b.val ≠ List.replicate 32 (0#u8) := by
    intro b member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | h | h | h | h
    · exact nzM
    · exact nzMint
    · exact nzT
    all_goals subst b; exact nonzeroBindings _ (by simp)
  obtain ⟨masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,whole⟩ :=
    whole_relative14 pool token loader vaultAuthority raw (bytes 0) (bytes 1) (bytes 3) (bytes 2)
      deployment registry authority binding (bytes 4) (bytes 5) masterBump laneBump pageBump vaultBump authorityBump
      base rest rent runtime fixed programsDifferent unique tokenKey nonzero chunks closed
  let images := EntryImages14 token base bytes masterImage laneImage pageImage
  let cells := Cells14 a images
  refine ⟨zero,bytes,masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,
    checked images g r lamports back inputs rootBytes _ _ pageBump vaultBump authorityBump uniqueA refGuardsDistinct14 handlesA,
    cells_at14 a images handlesA,returned,?_⟩
  intro carried cloneRow obs
  have result := whole cells lamports g r back carried cloneRow obs
  exact result.2.2.2.2.2

#print axioms relative_whole_and_consistent14
end AspisRefine.BorrowFix14
end
```

## AspisDepositRequestOne14.lean

Source: `lean/refine/AspisDepositRequestOne14.lean`; source_sha256 `2c05c081c49dca689967715622e5b2775ca3736dfa63a76d04ac592d9a3c4ef3`.

```lean
import AspisDepositRows14
import AspisPoolHashRequestFinding2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12

/-- The exact request instance consumed by this execution. This reuses the
POOL-HASH corrected domain; the false universal RequestCodecGoal12 is absent. -/
theorem request_one14 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    ∃ bytes request, RequestBytes12 ZeroDigest11 ZeroDigest11 (1#u32) = .ok bytes ∧ bytes.val.length = 80 ∧
      pair_forest.decode_pair_forest_deposit_instruction_v1 bytes = .ok (.Ok request) ∧
      request.owner_key = ZeroDigest11 ∧ request.salt = ZeroDigest11 ∧ request.amount = 1#u32 :=
  AspisRefine.PoolHash2.request_corrected_success2 row ZeroDigest11 ZeroDigest11 (1#u32)
    zero_canonical11 zero_canonical11 (by decide) (by decide)

/-- Reuse the compiled counterexample. It concerns the old universal target,
not the one-unit request used by the common execution. -/
theorem old_request_target_false14 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    ¬ RequestCodecGoal12 := AspisRefine.PoolHash2.request_goal_false2 row

#print axioms request_one14
#print axioms old_request_target_false14
end AspisRefine.BorrowFix14
end
```

## AspisDepositRows14.lean

Source: `lean/refine/AspisDepositRows14.lean`; source_sha256 `163049b51875dd89690946379ee74afb7cc3394b7fff43e690955e574084ef81`.

```lean
import AspisDepositPageFrontier13

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10

theorem sliceComparisonTotality13_of_adopted
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    AspisContracts.CoreArraySliceOps.poolSliceArrayNe := row

theorem pubkeyEqTotality13_of_adopted
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    AspisContracts.SdkTypeModels.poolPubkeyEq := row

theorem isOkAndTotality13_of_adopted
    (row : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd) :
    AspisContracts.CoreOptionResultCombinators.poolIsOkAnd := row

theorem optionResultTotality13_of_adopted
    (row : AspisContracts.CoreOptionResultCombinators.poolDeposit10) :
    AspisContracts.CoreOptionResultCombinators.poolDeposit10 := row

theorem asRefTotality13_of_adopted
    (row : AspisContracts.SdkTypeModels.poolAsRef10) :
    AspisContracts.SdkTypeModels.poolAsRef10 := row

/-- All five round-13 premises are projections of the unchanged Fixed10. -/
theorem five_premises_from_fixed14 (fixed : Fixed10) :
    AspisContracts.CoreArraySliceOps.poolSliceArrayNe ∧
    AspisContracts.SdkTypeModels.poolPubkeyEq ∧
    AspisContracts.CoreOptionResultCombinators.poolIsOkAnd ∧
    AspisContracts.CoreOptionResultCombinators.poolDeposit10 ∧
    AspisContracts.SdkTypeModels.poolAsRef10 :=
  ⟨fixed.2.2.2.2.1, fixed.1, fixed.2.2.2.2.2.1,
    fixed.2.2.2.2.2.2.2.1, fixed.2.2.2.2.2.2.2.2.1⟩

/-- The combinator returns successfully when its supplied closure does. -/
theorem is_ok_and_relative14
    (row : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    {T E F : Type} (inst : core.ops.function.FnOnce F T Bool)
    (f : F) (v : T) (b : Bool) (closure : inst.call_once f v = .ok b) :
    core.result.Result.is_ok_and inst (core.result.Result.Ok v : core.result.Result T E) f = .ok b := by
  rw [row T E F inst (.Ok v) f]; exact closure

/-- The Default instance is an explicit caller interpretation. -/
theorem unwrap_default_relative14
    (row : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    {T : Type} (inst : core.default.Default T) (v : T) (returns : inst.default = .ok v) :
    core.option.Option.unwrap_or_default inst none = .ok v := by
  rw [row.1 T inst none]; exact returns

/-- The byte row gives constructor totality on arrays; its first member
relates successful to_bytes observations. It does not quantify byte returns
for every supplied key. -/
theorem key_bytes_injective14
    (row : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (p q : solana_pubkey.Pubkey) (bytes : Array U8 32#usize)
    (hp : solana_pubkey.Pubkey.to_bytes p = .ok bytes)
    (hq : solana_pubkey.Pubkey.to_bytes q = .ok bytes) : p = q := by
  exact Result.ok_injective ((row.1 p bytes hp).symm.trans (row.1 q bytes hq))

#print axioms sliceComparisonTotality13_of_adopted
#print axioms pubkeyEqTotality13_of_adopted
#print axioms isOkAndTotality13_of_adopted
#print axioms optionResultTotality13_of_adopted
#print axioms asRefTotality13_of_adopted
#print axioms five_premises_from_fixed14
#print axioms is_ok_and_relative14
#print axioms unwrap_default_relative14
#print axioms key_bytes_injective14
end AspisRefine.BorrowFix14
end
```

## AspisDepositSelect14.lean

Source: `lean/refine/AspisDepositSelect14.lean`; source_sha256 `85aef85d36826e27ad310da81d10c73127b0f1c12c4001311eceeb34c5dc01e1`.

```lean
import AspisDepositLoad14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13

def ObsSelect14 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (laneBytes : Array U8 32#usize) (pageBytes : Array U8 8256#usize) (bump : U8)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok guard,release) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice pageBytes) ∧
  solana_pubkey.Pubkey.to_bytes (a 1).key = .ok laneBytes ∧
  solana_pubkey.Pubkey.find_program_address (PageSeeds13 laneBytes) pool = .ok ((a 2).key,bump)

/-- The page image uses the codec targets' returned bytes. No decoder
success is an observation: it is derived from the named page target. -/
theorem select_relative14
    (pool token loader : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (lane : Lane12) (laneBytes : Array U8 32#usize) (fixed : Fixed10)
    (digestTarget : DigestEncodingGoal12) (pageTarget : PageImageDecodesGoal13)
    (locationTarget : RootLocationGoal12)
    (indexOne : lane.tree.next_leaf_index = 1#u64)
    (canonical : CanonicalWords11 lane.tree.root) :
    ∃ pageImage : Array U8 8256#usize,
      ∀ (bump : U8) (guard : core.cell.Ref (Slice U8))
        (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit),
      ObsSelect14 pool (Accounts13 pool token loader raw) laneBytes pageImage bump guard release →
      pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 (Accounts13 pool token loader raw))
        (Accounts13 pool token loader raw 1) (Accounts13 pool token loader raw 2) lane (2#u64) =
        .ok (.Ok (.ExistingSamePage ⟨(raw 1).key,0#u64,0#u64,2#u16⟩,3#usize,8#usize)) := by
  obtain ⟨neRow,eqRow,_,optionRow,asRefRow⟩ := five_premises_from_fixed14 fixed
  obtain ⟨firstBytes,firstEncode⟩ := digestTarget ZeroDigest11 zero_canonical11
  obtain ⟨secondBytes,secondEncode⟩ := digestTarget lane.tree.root canonical
  refine ⟨PageImage13 laneBytes firstBytes secondBytes,?_⟩
  intro bump guard release obs
  obtain ⟨borrow,read,keyBytes,find⟩ := obs
  have keyBytes' : solana_pubkey.Pubkey.to_bytes (raw 1).key = .ok laneBytes := by
    simpa only [Accounts13] using keyBytes
  have constructed := fixed.2.1.1 (raw 1).key laneBytes keyBytes'
  obtain ⟨decode,retained⟩ := pageTarget neRow optionRow eqRow (raw 1).key laneBytes
    ZeroDigest11 lane.tree.root firstBytes secondBytes zero_canonical11 canonical
    constructed firstEncode secondEncode
  exact select_from_page13 pool token loader raw lane laneBytes _ bump fixed eqRow asRefRow
    locationTarget indexOne guard release borrow read keyBytes' find decode retained

#print axioms select_relative14
end AspisRefine.BorrowFix14
end
```

## AspisDepositSettle14.lean

Source: `lean/refine/AspisDepositSettle14.lean`; source_sha256 `f098882cd226b75498e831e77f3be8cd51c805443daaa3cbefb5743b5eac8ff8`.

```lean
import AspisDepositPlan14

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Validation parses the returned copy bytes, with no new Ref borrow. -/
theorem delta_relative14
    (token vaultAuthority : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (tokenKey : (a 7).key = token) (fixed : Fixed10)
    (base : account_write.AccountCopyV1)
    (mint sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (a 3).key)
    (sourceCtor : solana_pubkey.Pubkey.new_from_array sourceAuthorityBytes = .ok (a 5).key)
    (vaultCtor : solana_pubkey.Pubkey.new_from_array vaultAuthorityBytes = .ok vaultAuthority)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) :
    vault.validate_exact_deposit_delta_v1 (TokenSlice10 a) (Plan14 token a)
      (TokenImage10 base token (Head14 mint sourceAuthorityBytes) (0#u8)).copied_data.deref
      (TokenImage10 base token (Head14 mint vaultAuthorityBytes) (1#u8)).copied_data.deref = .ok (.Ok ()) := by
  have sourceParse := token_parses14 base token (a 3).key (a 5).key mint sourceAuthorityBytes (0#u8) mintCtor sourceCtor
  have vaultParse := token_parses14 base token (a 3).key vaultAuthority mint vaultAuthorityBytes (1#u8) mintCtor vaultCtor
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have d0 : core.num.U64.from_le_bytes (AmountArray10 (0#u8)) = 0#u64 := by rfl
  have d1 : core.num.U64.from_le_bytes (AmountArray10 (1#u8)) = 1#u64 := by rfl
  simp [vault.validate_exact_deposit_delta_v1,exact_five10 a unique fixed.1,
    Slice.index_usize,Array.index_usize,Array.make_val,Plan14,tokenKey,tokenId,eqRow,
    core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,sourceParse,vaultParse,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,d0,d1]

def ObsSettle14 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (sourceHead vaultHead : Array U8 64#usize)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit) : Prop :=
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (a 4,back 4) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (a 3,back 3) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 6) = .ok (a 6,back 6) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (a 5,back 5) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 7) = .ok (a 7,back 7) ∧
  account_write.invoke_copy_two_v1 (Plan14 token a).instruction (SettlementSlice10 a) 0#usize 2#usize =
    .ok (.Ok (SourceCopy10 token a cells lamports base sourceHead,VaultCopy10 token a cells lamports base vaultHead))

theorem source_copy_bytes14 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (head : Array U8 64#usize) :
    (SourceCopy10 token a cells lamports base head).copied_data.deref =
      (TokenImage10 base token head (0#u8)).copied_data.deref := by
  simp [SourceCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val]

theorem vault_copy_bytes14 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (head : Array U8 64#usize) :
    (VaultCopy10 token a cells lamports base head).copied_data.deref =
      (TokenImage10 base token head (1#u8)).copied_data.deref := by
  simp [VaultCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val]

theorem settle_relative14
    (token vaultAuthority : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (tokenKey : (a 7).key = token) (fixed : Fixed10)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (mint sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (a 3).key)
    (sourceCtor : solana_pubkey.Pubkey.new_from_array sourceAuthorityBytes = .ok (a 5).key)
    (vaultCtor : solana_pubkey.Pubkey.new_from_array vaultAuthorityBytes = .ok vaultAuthority)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (obs : ObsSettle14 token a cells lamports base (Head14 mint sourceAuthorityBytes)
      (Head14 mint vaultAuthorityBytes) back) :
    pair_forest.settle_deposit_transfer_v1 solana runtime (EntrySlice10 a) 3#usize (Plan14 token a) =
      .ok (.Ok (),runtime) := by
  obtain ⟨c4,c3,c6,c5,c7,copy⟩ := obs
  obtain ⟨release,reorder⟩ := settlement_infos10 a unique fixed.1 _ _ _ _ _ c4 c3 c6 c5 c7
  have delta := delta_relative14 token vaultAuthority a unique tokenKey fixed base mint sourceAuthorityBytes
    vaultAuthorityBytes mintCtor sourceCtor vaultCtor tokenId
  have deltaCopy : vault.validate_exact_deposit_delta_v1 (TokenSlice10 a) (Plan14 token a)
      (SourceCopy10 token a cells lamports base (Head14 mint sourceAuthorityBytes)).copied_data.deref
      (VaultCopy10 token a cells lamports base (Head14 mint vaultAuthorityBytes)).copied_data.deref = .ok (.Ok ()) := by
    rw [source_copy_bytes14,vault_copy_bytes14]
    exact delta
  unfold pair_forest.settle_deposit_transfer_v1
  rw [token_end10]
  simp only [lift,bind_ok,uncurry_apply_pair,token_suffix10,reorder]
  have ss : Array.to_slice (Array.make 5#usize [a 4,a 3,a 6,a 5,a 7]) = SettlementSlice10 a := by
    apply Slice.ext
    simp [SettlementSlice10]
  simp only [processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1,
    ss,copy,bind_ok,try_ok10,uncurry_apply_pair,deltaCopy]


#print axioms delta_relative14
#print axioms source_copy_bytes14
#print axioms vault_copy_bytes14
#print axioms settle_relative14
end AspisRefine.BorrowFix14
end
```

## AspisDepositTokenImages14.lean

Source: `lean/refine/AspisDepositTokenImages14.lean`; source_sha256 `99e8cfbf2601095953cfa2a2c3830867957c892eea6ecd2de1a573f2988bb37e`.

```lean
import AspisDepositSelect14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

def Head14 (mint authority : Array U8 32#usize) : Array U8 64#usize :=
  Array.make 64#usize (mint.val ++ authority.val) (by simp [Array.length_eq])

def MintImage14 : Array U8 82#usize :=
  Array.make 82#usize (List.replicate 45 (0#u8) ++ [1#u8] ++ List.replicate 36 (0#u8))

def ZeroSlice14 (n : Nat) (h : n ≤ Usize.max) : Slice U8 :=
  Slice.from (List.replicate n (0#u8)) (by simpa)

/-- Symbolic scan: a zero slice stays zero, without unfolding a concrete
iterator graph. The increasing index is bounded by the slice width. -/
theorem zero_scan14 (bytes : Slice U8) (zero : ∀ b ∈ bytes.val, b = 0#u8)
    (i : Usize) (bound : i.val ≤ bytes.val.length) :
    vault.require_zero_loop bytes false i = .ok false := by
  unfold vault.require_zero_loop
  rw [loop]
  simp only [vault.require_zero_loop.body, Bool.false_eq_true, ite_false]
  by_cases hi : i < Slice.len bytes
  · rw [if_pos hi]
    have idx : i.val < bytes.val.length := by simpa only [UScalar.lt_equiv,Slice.len_val] using hi
    have read : Slice.index_usize bytes i = .ok (0#u8) := by
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem idx,
        zero _ (List.getElem_mem idx)]
    rw [read]
    simp only [bind_ok,lift]
    have bb : (0#u8 != 0#u8) = false := by decide
    rw [bb]
    have next : (Usize.wrapping_add i (1#usize)).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq]
      apply Nat.mod_eq_of_lt
      have width := bytes.property
      have maxb : Usize.max < UScalar.size .Usize := by
        cases System.Platform.numBits_eq <;> simp [UScalar.size,Usize.size,Usize.max,Usize.numBits, *]
      simp only [UScalar.ofNatCore_val_eq]
      omega
    simpa only [vault.require_zero_loop,vault.require_zero_loop.body,bind_ok,lift]
      using zero_scan14 bytes zero (Usize.wrapping_add i (1#usize)) (by rw [next]; omega)
  · simp [hi]
termination_by bytes.val.length - i.val
decreasing_by
  have width := bytes.property
  simp_wf
  have idx : i.val < bytes.val.length := by simpa only [UScalar.lt_equiv,Slice.len_val] using hi
  have maxb : Usize.max < UScalar.size .Usize := by
    cases System.Platform.numBits_eq <;> simp [UScalar.size,Usize.size,Usize.max,Usize.numBits, *]
  change bytes.val.length - (i.val + 1) % Usize.size < bytes.val.length - i.val
  have ms : Usize.max < Usize.size := by simpa only [UScalar.size,UScalarTy.Usize_numBits_eq,Usize.size,Usize.numBits] using maxb
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem zero_slice14 (n : Nat) (h : n ≤ Usize.max) :
    vault.require_zero (ZeroSlice14 n h) = .ok (.Ok ()) := by
  have scan := zero_scan14 (ZeroSlice14 n h) (by simp [ZeroSlice14]) (0#usize) (by simp)
  simp [vault.require_zero,scan]

theorem coption_pubkey_zero14 :
    vault.parse_coption_pubkey (ZeroSlice14 36 (by scalar_tac)) = .ok (.Ok none) := by
  have zero := zero_slice14 32 (by scalar_tac)
  simp [vault.parse_coption_pubkey,ZeroSlice14,Slice.len,Slice.index_usize,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    vault.token_array,core.array.TryFromArrayCopySlice.try_from,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,
    List.slice,zero,bind_tc_eq,lift,Array.from_val,Array.make_val,Slice.drop] at *
  rfl

theorem coption_u64_zero14 :
    vault.parse_coption_u64 (ZeroSlice14 12 (by scalar_tac)) = .ok (.Ok none) := by
  have zero := zero_slice14 8 (by scalar_tac)
  simp [vault.parse_coption_u64,ZeroSlice14,Slice.len,Slice.index_usize,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    vault.token_array,core.array.TryFromArrayCopySlice.try_from,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,
    List.slice,zero,bind_tc_eq,lift,Array.from_val,Array.make_val,Slice.drop] at *
  rfl

/-- The initialized mint has no mint or freeze authority. -/
theorem mint_parses14 :
    vault.parse_legacy_mint_v1 (Array.to_slice MintImage14) = .ok (.Ok ⟨0#u64,0#u8⟩) := by
  have pk := coption_pubkey_zero14
  simp only [ZeroSlice14,List.replicate] at pk
  simp [vault.parse_legacy_mint_v1,MintImage14,Array.to_slice,Array.make_val,Slice.len,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,
    vault.LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES,vault.TOKEN_MINT_FREEZE_AUTHORITY_OFFSET,
    vault.TOKEN_MINT_INITIALIZED_OFFSET,vault.TOKEN_MINT_DECIMALS_OFFSET,vault.TOKEN_MINT_SUPPLY_OFFSET,
    Slice.index_usize,Slice.drop,List.slice,pk,vault.token_array,
    core.array.TryFromArrayCopySlice.try_from,Array.from_val,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,lift]
  rfl

/-- The parser's only key observations are the two constructors at the
mint and authority slices. The amount bytes are a defined decoder term. -/
theorem token_parses14
    (base : account_write.AccountCopyV1) (token mintKey authorityKey : solana_pubkey.Pubkey)
    (mint authority : Array U8 32#usize) (n : U8)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok mintKey)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authority = .ok authorityKey) :
    vault.parse_legacy_token_account_v1
      (TokenImage10 base token (Head14 mint authority) n).copied_data.deref =
      .ok (.Ok ⟨mintKey,authorityKey,core.num.U64.from_le_bytes (AmountArray10 n),false,false,0#u64,false⟩) := by
  have pk := coption_pubkey_zero14
  have u64 := coption_u64_zero14
  simp only [ZeroSlice14,List.replicate] at pk u64
  simp [vault.parse_legacy_token_account_v1,TokenImage10,Head14,
    alloc.vec.Vec.deref,alloc.vec.Vec.val,Array.to_slice,Array.make_val,Slice.len,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,
    vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES,vault.TOKEN_ACCOUNT_DELEGATE_OFFSET,
    vault.TOKEN_ACCOUNT_STATE_OFFSET,vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED,
    vault.TOKEN_ACCOUNT_IS_NATIVE_OFFSET,vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET,
    vault.TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET,vault.TOKEN_ACCOUNT_MINT_OFFSET,
    vault.TOKEN_ACCOUNT_AUTHORITY_OFFSET,vault.TOKEN_ACCOUNT_AMOUNT_OFFSET,
    Slice.index_usize,Slice.drop,List.slice,pk,u64,vault.token_array,
    core.array.TryFromArrayCopySlice.try_from,Array.from_val,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,mintCtor,authorityCtor,bind_tc_eq,lift,
    mint.length_eq,authority.length_eq,AmountArray10,List.drop_append,List.take_append,List.getElem?_append]
  constructor <;> rfl

#print axioms zero_scan14
#print axioms zero_slice14
#print axioms coption_pubkey_zero14
#print axioms coption_u64_zero14
#print axioms mint_parses14
#print axioms token_parses14
end AspisRefine.BorrowFix14
end
```

## AspisDepositUnique14.lean

Source: `lean/refine/AspisDepositUnique14.lean`; source_sha256 `82a74e4ad5de98547e2b9954a22c0cfe62596ce3805d93b31ec463b132240e2f`.

```lean
import AspisDepositSelect14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix12
attribute [local instance] Classical.propDecidable

theorem unique_eight14 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (EntrySlice10 a) = .ok (.Ok ()) := by
  obtain ⟨zero,ctor,_⟩ := bytesRow.2 (Array.repeat 32#usize (0#u8))
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have w0 : Usize.wrapping_add (0#usize) (1#usize) = 1#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w1 : Usize.wrapping_add (1#usize) (1#usize) = 2#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize := by
    exact AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  simp [processor.require_unique_accounts,processor.UNIQUE_ACCOUNTS_MAX,
    processor.account_key_or_zero,EntrySlice10,Slice.len,Slice.index_usize,ctor]
  unfold processor.keys_repeat processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,
    unique.eq_iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9])

#print axioms unique_eight14
end AspisRefine.BorrowFix14
end
```
