import AspisRolloverOwnedTables34
import AspisRolloverLoad30

/-! Round 34. The emitted `load_deposit_inputs_v1` over the eleven-account slice of
`Accounts34` (next page program-owned). Statement and proof of `load_relative30` with
the table `Accounts34`; the load reads indices 0, 1 and 2 only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix28 AspisRefine.Pool.VaultCons AspisRefine.BorrowFix26 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem load_relative34
    (pool token loader system nativeLoader : solana_pubkey.Pubkey) (raw : Nat → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump : U8) (fixed : Fixed10)
    (nonzero : ∀ bytes ∈ [poolBytes,mint,tokenBytes,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (masterTarget : MasterCodecGoal12)
    (noteTarget : NoteCommitmentGoal12) (laneTarget : DepositLaneGoal12)
    (singleTarget : SingleOutputGoal12)
    (chunksTotality13 : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts34 pool token loader system nativeLoader raw
    ∃ (empty : EmptyRoots12) (tree : Tree12) (masterImage : Array U8 384#usize)
      (inputs : pair_forest.DepositInputsV1),
      empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧
      inputs.amount = 1#u32 ∧
      inputs.lane = ⟨laneBump,poolBytes,inputs.lane.lane_id,tree⟩ ∧
      inputs.lane.lane_id.val < 8 ∧
      inputs.lane.tree.next_leaf_index = 255#u64 ∧
      inputs.append.leaf_index = 255#u64 ∧
      inputs.append.root_sequence.val = 256 ∧ CanonicalWords11 inputs.append.root ∧
      inputs.master.identity.pool = poolBytes ∧
      CanonicalWords11 inputs.lane.tree.root ∧
      inputs.master = MasterValue12 poolBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump ∧
      littleEndian1 (((AspisRefine.PoolHash3.laneBytes3 poolBytes inputs.lane.lane_id laneBump
        inputs.lane.tree).val.drop 88).take 8) = 255 ∧
      ∀ (gM gL : core.cell.Ref (Slice U8))
        (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit),
      ObsLoad28 pool a inputs.master inputs.lane masterImage
        (AspisRefine.PoolHash3.laneBytes3 poolBytes inputs.lane.lane_id laneBump inputs.lane.tree) gM gL rM rL →
      pair_forest.load_deposit_inputs_v1 pool (Entry30 a) OneData10 = .ok (.Ok inputs) := by
  obtain ⟨sliceComparisonTotality13,pubkeyEqTotality13,isOkAndTotality13,optionResultTotality13,asRefTotality13⟩ := five_premises_from_fixed14 fixed
  dsimp only
  have rows : Fixed10 := ⟨pubkeyEqTotality13,fixed.2.1,fixed.2.2.1,fixed.2.2.2.1,
    sliceComparisonTotality13,isOkAndTotality13,fixed.2.2.2.2.2.2.1,
    optionResultTotality13,asRefTotality13,fixed.2.2.2.2.2.2.2.2.2.1,
    fixed.2.2.2.2.2.2.2.2.2.2⟩
  let a := Accounts34 pool token loader system nativeLoader raw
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
  obtain ⟨leaf,singleOk,digest,digestOk,digestCanonical⟩ :=
    singleTarget commitment canonical
  obtain ⟨empty,tree,append,nextImage,emptyOk,emptyCanonical,emptyChain,indexEq,rootCanonical,frontierCanonical,
    shape,valid,laneEncode,laneDecode,laneCounter,appendOk,leafIndex,sequenceOk,nextCanonical⟩ :=
    AspisRefine.PoolHash30.rollover_lane_targets30 sliceComparisonTotality13 poolBytes laneId laneBump digest
      nonzeroPool laneRange digestCanonical
  have below : ¬ (tree.next_leaf_index ≥ 1048576#u64) := by rw [indexEq]; scalar_tac
  let inputs : pair_forest.DepositInputsV1 := ⟨1#u32,master,⟨laneBump,poolBytes,laneId,tree⟩,append,nextImage⟩
  refine ⟨empty,tree,masterImage,inputs,emptyOk,rfl,rfl,laneRange,indexEq,leafIndex,sequenceOk,nextCanonical,rfl,rootCanonical,rfl,laneCounter,?_⟩
  intro gM gL rM rL obs
  obtain ⟨borrowM,readM,keyBytes,pdaM,borrowL,readL,pdaL⟩ := obs
  have normalizedMaster : MasterInfo12 (a 0) pool = a 0 := by simp [a,Accounts34,MasterInfo12]
  have masterOk := terminal_master_from_image12 pool (a 0) master masterImage rows gM rM
    (by simpa only [normalizedMaster] using borrowM) readM masterDecode keyBytes pdaM
  rw [normalizedMaster] at masterOk
  have laneDecoded := lane_boundary13 pool (a 0).key (a 1) poolBytes laneId laneBump tree empty
    (AspisRefine.PoolHash3.laneBytes3 poolBytes laneId laneBump tree) rows sliceComparisonTotality13
    pubkeyEqTotality13 isOkAndTotality13 optionResultTotality13 asRefTotality13 laneRange
    (by simp [a,Accounts34]) (by simp [a,Accounts34]) (by simp [a,Accounts34]) (by simp [a,Accounts34])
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
  simp [Entry30,Slice.len,Slice.index_usize,requestDecode,
    pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX,
    pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX,masterOk,ownerEq,saltEq,amountEq,
    master,MasterValue12,commitmentOk,laneOk,shiftNonzero,laneDecoded,indexEq,below,capacity,
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,singleOk,andThen,digestOk,
    pair_forest.load_deposit_inputs_v1.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairLeafWitnessV1ResultArrayM318PoolV1PairLeafErrorV1,
    pair_forest.load_deposit_inputs_v1.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairLeafWitnessV1ResultArrayM318PoolV1PairLeafErrorV1.call_once,
    appendOk,inputs,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms load_relative34
end AspisRefine.BorrowFix34
end
