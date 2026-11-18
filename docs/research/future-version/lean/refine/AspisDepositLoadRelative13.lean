import AspisDepositLoadEnvironment13

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix13
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
attribute [local instance] Classical.propDecidable

/-- Every conjunct is one primitive SDK observation. The lane's two
borrow sites share the same equation and the same guard/image. -/
def ObsLoad13 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (lane : Lane12) (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (gM gL : core.cell.Ref (Slice U8))
    (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 0) = .ok (.Ok gM,rM) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref gM = .ok (Array.to_slice masterImage) ∧
  solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master.identity.pool ∧
  solana_pubkey.Pubkey.create_program_address (MasterSeeds12 master.identity.asset_mint master.bump) pool = .ok (.Ok (a 0).key) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok gL,rL) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref gL = .ok (Array.to_slice laneImage) ∧
  solana_pubkey.Pubkey.create_program_address (LaneSeeds13 lane.master lane.lane_id lane.bump) pool = .ok (.Ok (a 1).key)

/-- The first actual handler sub-result, relative to the named computation
frontiers and the master/lane primitive SDK observations. Existential bytes
are the encoder outputs; the commitment and lane id stay symbolic. -/
theorem load_relative13
    (pool token loader : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump : U8) (fixed : Fixed10)
    (sliceComparisonTotality13 : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pubkeyEqTotality13 : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (isOkAndTotality13 : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (optionResultTotality13 : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (asRefTotality13 : AspisContracts.SdkTypeModels.poolAsRef10)
    (nonzero : ∀ bytes ∈ [poolBytes,mint,tokenBytes,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (requestTarget : RequestCodecGoal12) (masterTarget : MasterCodecGoal12)
    (noteTarget : NoteCommitmentGoal12) (laneTarget : DepositLaneGoal12)
    (singleTarget13 : SingleOutputGoal12) (entryTarget : EntryLaneCodecGoal12) (appendTarget : PrepareAppendGoal12)
    (chunksTotality13 : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    have rows : Fixed10 := ⟨pubkeyEqTotality13,fixed.2.1,fixed.2.2.1,fixed.2.2.2.1,
    sliceComparisonTotality13,isOkAndTotality13,fixed.2.2.2.2.2.2.1,
    optionResultTotality13,asRefTotality13,fixed.2.2.2.2.2.2.2.2.2.1,
    fixed.2.2.2.2.2.2.2.2.2.2⟩
  let a := Accounts13 pool token loader raw
    ∃ (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (laneHeader : Array U8 88#usize) (laneTail : Array U8 672#usize),
      inputs.amount = 1#u32 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
      inputs.append.root_sequence.val = 2 ∧ CanonicalWords11 inputs.append.root ∧
      Array.to_slice laneImage = LaneCounter10 laneHeader laneTail ∧
      inputs.master.identity.pool = poolBytes ∧
      ∀ (gM gL : core.cell.Ref (Slice U8))
        (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit),
      ObsLoad13 pool a inputs.master inputs.lane masterImage laneImage gM gL rM rL →
      pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) OneData10 = .ok (.Ok inputs) := by
  dsimp only
  let a := Accounts13 pool token loader raw
  let master := MasterValue12 poolBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump
  obtain ⟨requestBytes,request,requestEncode,requestLength,requestDecode,ownerEq,saltEq,amountEq⟩ :=
    requestTarget sliceComparisonTotality13 ZeroDigest11 ZeroDigest11 (1#u32)
      zero_canonical11 zero_canonical11 (by decide) (by decide)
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
  refine ⟨masterImage,laneImage,inputs,laneHeader,laneTail,rfl,indexOne,?_,nextCanonical,laneCounter,rfl,?_⟩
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

#print axioms load_relative13
end AspisRefine.BorrowFix13
end
