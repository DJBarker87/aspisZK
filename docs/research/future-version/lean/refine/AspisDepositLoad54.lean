import AspisDepositLoad14
import AspisSharedLaneConflict46

/-! Round 54, part 1b. The deposit's input load with the lane tree and the appended tree exposed.

`load_relative54` is `load_relative14` (AspisDepositLoad14.lean:15) with one more conjunct, `LoadFacts54`, about the same `inputs` and
`laneImage` that the round 14 statement returns. It reads the lane the deposit loads, the tree it appends to and the tree it appends
to produce, off the emitted functions' results (the closed targets `entryTarget`, `noteTarget`, `laneTarget`, `singleTarget`, `appendTarget`
are used exactly as in round 14):

* the lane is the first-append tree of the lane account (index 1), validated by the emitted `validate_with_empty_roots`
  (`first_tree_valid54`: round 52's `two_leaf_tree52` argument at index 0), and the loaded lane image is `laneBytes3 .. tree`;
* the appended tree `next` has index 2, canonical root and frontier, frontier shape for 2, passes `validate_with_empty_roots`, is the
  result of `append_one_to_validated_with_empty_roots` on the loaded tree and the note's leaf digest, `inputs.append.root = next.root`, and
  the image the deposit writes is `laneBytes3 .. next` (`deposit_next54`: `deposit_next_counter46`'s argument with the whole image
  instead of its counter);
* the master image is the encoder's result for `inputs.master`;
* the commitment, its lane, and the leaf digest are the emitted `pool_v1_note_commitment`, `pool_v1_pair_forest_deposit_lane_v1`,
  `single_output` and `leaf_digest` results.
No digest, tree or recurrence is evaluated. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix54
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.incremental_merkle
attribute [local instance] Classical.propDecidable
attribute [local irreducible] treeImage3

/-- The first-append tree of the lane account is valid for the emitted fixed table. -/
theorem first_tree_valid54 (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) (leaf : Digest12) (hl : CanonicalWords11 leaf)
    (tree : Tree12) (append : AppendOneV1)
    (first : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
      ⟨0#u64,Array.repeat 8#usize (0#u32),Array.make 20#usize (empty.val.take 20)⟩ leaf empty = .ok (.Ok (tree,append))) :
    IncrementalMerkleTreeV1.validate_with_empty_roots tree empty = .ok (.Ok ()) := by
  obtain ⟨table,success,emptyCanonical,chain⟩ := fixed_pair_empty_chain3
  have same : table = empty := Result.ok_injective (success.symm.trans emptyOk)
  subst same
  let frontier : Frontier12 := Array.make 20#usize (table.val.take 20) (by simp)
  have fc : CanonicalNodes12 frontier := by
    intro x hx
    have member : x ∈ table.val.take 20 := by simpa only [frontier,Array.make_val] using hx
    exact emptyCanonical x (List.mem_of_mem_take member)
  have fs : FrontierShape12 (0#u64) frontier table := by
    intro i _
    simp [frontier,show i.val < 20 from i.isLt]
  obtain ⟨next,append',success',_,_,_,_,_,_,_,valid⟩ :=
    append_coherent3 (0#u64) (Array.repeat 8#usize (0#u32)) leaf frontier table (by decide) hl fc emptyCanonical fs chain
  have eq := Result.ok_injective (first.symm.trans success')
  have pair := core.result.Result.Ok.inj eq
  have treeEq : tree = next := (Prod.mk.inj pair).1
  rw [treeEq]
  exact valid

/-- `deposit_next_counter46` with the whole prepared image: the deposit's append to a lane tree of index 1. -/
theorem deposit_next54 (master : Array U8 32#usize) (laneId bump : U8) (tree : Tree12)
    (leaf : Digest12) (empty : EmptyRoots12) (append : AppendOneV1) (bytes : Array U8 768#usize)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (masterNonzero : master.val ≠ List.replicate 32 (0#u8)) (laneRange : laneId.val < 8)
    (indexOne : tree.next_leaf_index = 1#u64)
    (leafCanonical : CanonicalWords11 leaf) (frontierCanonical : CanonicalNodes12 tree.frontier)
    (shape : FrontierShape12 1#u64 tree.frontier empty)
    (prep : pair_forest.prepare_deposit_append_v1
      { bump := bump, master := master, lane_id := laneId, tree := tree } laneId leaf =
        .ok (.Ok (append,bytes))) :
    ∃ next : Tree12,
      IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots tree leaf empty = .ok (.Ok (next,append)) ∧
      next.next_leaf_index = 2#u64 ∧ CanonicalWords11 next.root ∧ CanonicalNodes12 next.frontier ∧
      FrontierShape12 2#u64 next.frontier empty ∧
      IncrementalMerkleTreeV1.validate_with_empty_roots next empty = .ok (.Ok ()) ∧
      append.root = next.root ∧ append.root_sequence = 2#u64 ∧
      bytes = laneBytes3 master laneId bump next := by
  rcases tree with ⟨n,oldRoot,frontier⟩
  simp only at indexOne frontierCanonical shape prep ⊢
  subst indexOne
  obtain ⟨empty0,emptyOk0,emptyCanonical,emptyChain⟩ := fixed_pair_empty_chain3
  have same : empty0 = empty := Result.ok_injective (emptyOk0.symm.trans emptyOk)
  subst same
  obtain ⟨next,append',success,index,leafIndex,sequence,root,rootCanonical,nodesCanonical,nextShape,valid⟩ :=
    append_coherent3 1#u64 oldRoot leaf frontier empty0 (by decide) leafCanonical frontierCanonical
      emptyCanonical shape emptyChain
  have nv : next.next_leaf_index.val = 2 := by rw [index]; rfl
  have nextIndex : next.next_leaf_index = 2#u64 := by
    apply UScalar.eq_of_val_eq
    rw [nv]; rfl
  have encode := lane_encode3 master laneId bump next empty0 masterNonzero laneRange (by omega) valid
  have computed : pair_forest.prepare_deposit_append_v1
      { bump := bump, master := master, lane_id := laneId, tree := ⟨1#u64,oldRoot,frontier⟩ } laneId leaf =
        .ok (.Ok (append',laneBytes3 master laneId bump next)) := by
    unfold pair_forest.prepare_deposit_append_v1
    simp only [emptyOk0,success,encode,bind_ok,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq]
    change (do
      let r2 ← aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
        ⟨bump,master,laneId,next⟩ empty0
      let r3 ← core.result.Result.map_err
        pair_forest.prepare_deposit_append_v1.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError r2 ()
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | .Continue value => .ok (core.result.Result.Ok (append',value))
      | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (aspis_statement.pool_v1.incremental_merkle.AppendOneV1 × Array U8 768#usize) solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError residual) = _
    simp only [encode,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq]
  have eq := Result.ok_injective (prep.symm.trans computed)
  have pair := core.result.Result.Ok.inj eq
  have appendEq : append = append' := (Prod.mk.inj pair).1
  have bytesEq : bytes = laneBytes3 master laneId bump next := (Prod.mk.inj pair).2
  subst appendEq
  refine ⟨next,success,nextIndex,rootCanonical,nodesCanonical,?_,valid,root,?_,bytesEq⟩
  · rw [← nextIndex]; exact nextShape
  · rw [sequence, nextIndex]

/-- What the load exposes about the lane and the appended tree. -/
def LoadFacts54 (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (inputs : pair_forest.DepositInputsV1) : Prop :=
  ∃ (empty : EmptyRoots12) (commitment : Digest12)
    (leaf : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1) (digest : Digest12) (next : Tree12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧
    aspis_statement.pool_v1.format.pool_v1_note_commitment ZeroDigest11 (1#u32) (1#u32) ZeroDigest11 = .ok commitment ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
      .ok (.Ok inputs.lane.lane_id) ∧ inputs.lane.lane_id.val < 8 ∧
    aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok leaf) ∧
    aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest leaf = .ok (.Ok digest) ∧
    CanonicalWords11 digest ∧
    CanonicalWords11 inputs.lane.tree.root ∧
    CanonicalNodes12 inputs.lane.tree.frontier ∧ FrontierShape12 1#u64 inputs.lane.tree.frontier empty ∧
    IncrementalMerkleTreeV1.validate_with_empty_roots inputs.lane.tree empty = .ok (.Ok ()) ∧
    laneImage = laneBytes3 inputs.lane.master inputs.lane.lane_id inputs.lane.bump inputs.lane.tree ∧
    IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots inputs.lane.tree digest empty =
      .ok (.Ok (next,inputs.append)) ∧
    next.next_leaf_index = 2#u64 ∧ CanonicalWords11 next.root ∧ CanonicalNodes12 next.frontier ∧
    FrontierShape12 2#u64 next.frontier empty ∧
    IncrementalMerkleTreeV1.validate_with_empty_roots next empty = .ok (.Ok ()) ∧
    inputs.append.root = next.root ∧ inputs.append.root_sequence = 2#u64 ∧
    inputs.next_lane_image = laneBytes3 inputs.lane.master inputs.lane.lane_id inputs.lane.bump next ∧
    pair_forest.prepare_deposit_append_v1 inputs.lane inputs.lane.lane_id digest = .ok (.Ok (inputs.append,inputs.next_lane_image)) ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 inputs.master = .ok (.Ok masterImage)

theorem load_relative54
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
      inputs.lane.master = poolBytes ∧ inputs.lane.bump = laneBump ∧
      LoadFacts54 masterImage laneImage inputs ∧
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
  have treeValid := first_tree_valid54 empty emptyOk ZeroDigest11 zero_canonical11 tree firstAppend firstOk
  have laneImageEq : laneImage = laneBytes3 poolBytes laneId laneBump tree := by
    have e := Result.ok_injective (laneEncode.symm.trans
      (lane_encode3 poolBytes laneId laneBump tree empty nonzeroPool laneRange (by rw [indexOne]; decide) treeValid))
    exact core.result.Result.Ok.inj e
  obtain ⟨next,nextAppend,nextIndex,nextRoot,nextNodes,nextShape,nextValid,appendRoot,appendSeq,imageEq⟩ :=
    deposit_next54 poolBytes laneId laneBump tree digest empty append nextImage emptyOk nonzeroPool laneRange
      indexOne digestCanonical frontierCanonical (by simpa only [indexOne] using frontierShape) appendOk
  have facts : LoadFacts54 masterImage laneImage inputs :=
    ⟨empty,commitment,leaf,digest,next,emptyOk,commitmentOk,laneOk,laneRange,singleOk,digestOk,digestCanonical,
      rootCanonical,frontierCanonical,by simpa only [indexOne] using frontierShape,treeValid,laneImageEq,nextAppend,nextIndex,nextRoot,
      nextNodes,nextShape,nextValid,appendRoot,appendSeq,imageEq,appendOk,masterEncode⟩
  refine ⟨masterImage,laneImage,inputs,laneHeader,laneTail,rfl,indexOne,?_,nextCanonical,laneCounter,rfl,rootCanonical,rfl,rfl,rfl,facts,?_⟩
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

#print axioms first_tree_valid54
#print axioms deposit_next54
#print axioms load_relative54
end AspisRefine.BorrowFix54
end
