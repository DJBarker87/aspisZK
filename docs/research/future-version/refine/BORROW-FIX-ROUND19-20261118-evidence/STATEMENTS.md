# Round 19 full statements and source locations

All definitions, binders and proof bodies are reproduced below. Each code line is identified by its source line number in the declaration index. These are local source helpers and a relative load-prefix witness. No whole-handler satisfier or withdrawal Layer 1 refinement is claimed.

## docs/research/future-version/lean/refine/AspisWithdrawCheckpoint19.lean

Source SHA256: `dcd994c5fb6b5eb67e2474584efff46cfe1b262ef4f5d088b60b3cbacc9b15cd`.

- 13: `CheckpointSeeds19`
- 19: `CheckpointInfo19`
- 24: `ObsCheckpoint19`
- 34: `checkpoint_from_image19`
- 62: `CheckpointValue19`
- 65: `WithdrawalValue19`
- 68: `checkpoint_request_bindings19`
- 84: `checkpoint_image_relative19`

```lean
import AspisWithdrawVacuityFrontier18
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

/-- Four seeds, including this image's retained sequence and stored bump. -/
def CheckpointSeeds19 (master : Array U8 32#usize) (sequence : U64) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
    Array.to_slice master,Array.to_slice (core.num.U64.to_le_bytes sequence),
    Array.to_slice (Array.make 1#usize [bump])])

/-- The checkpoint role is readonly and nonsigning; supplied keys and cells stay. -/
def CheckpointInfo19 (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo) :=
  MasterInfo12 info pool

/-- Primitive observations at the retained checkpoint, including the master
byte observation reused by the load's master and lane sites. -/
def ObsCheckpoint19 (pool master : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (c : Checkpoint18) (image : Array U8 192#usize) (guard : Guard14) (release : Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard,release) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice image) ∧
  solana_pubkey.Pubkey.to_bytes master = .ok c.master ∧
  solana_pubkey.Pubkey.create_program_address
    (CheckpointSeeds19 c.master c.checkpoint_sequence c.bump) pool = .ok (.Ok info.key)

/-- Positive SDK-to-checkpoint boundary; the decoder precursor is plain
computation and will be selected from the named codec target. -/
theorem checkpoint_from_image19
    (pool master : solana_pubkey.Pubkey) (raw : solana_account_info.AccountInfo)
    (c : Checkpoint18) (image : Array U8 192#usize) (fixed : Fixed10)
    (guard : Guard14) (release : Release14)
    (decoded : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
      (Array.to_slice image) = .ok (.Ok c))
    (obs : ObsCheckpoint19 pool master (CheckpointInfo19 pool raw) c image guard release) :
    pair_forest.decode_terminal_checkpoint_box_v1 pool master (CheckpointInfo19 pool raw) = .ok (.Ok c) := by
  obtain ⟨borrow,read,bytes,pda⟩ := obs
  have eqRow := fixed.1
  have combinator := fixed.2.2.2.2.2.1
  have asRef := fixed.2.2.2.2.2.2.2.2.1 master c.master bytes
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  simp only [CheckpointSeeds19] at pda
  simp [pair_forest.decode_terminal_checkpoint_box_v1,
    pair_forest.decode_retained_pair_forest_checkpoint_account_v1,
    history.require_program_account,CheckpointInfo19,MasterInfo12,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,eqRow,
    borrow,read,decoded,bytes,asRef,pda,combinator,registry.stored_bump_address_matches,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,byte_zip_self12,lift,bind_tc_eq] at *

/-- A checkpoint and request share these fields by construction. No SDK
result or successful helper is stored in these values. -/
def CheckpointValue19 (master deployment : Array U8 32#usize) (bump : U8) : Checkpoint18 :=
  ⟨bump,master,deployment,1#u64,ZeroDigest11,Array.repeat 8#usize (1#u64)⟩

def WithdrawalValue19 (master deployment destination : Array U8 32#usize) : WithdrawalPublic18 :=
  ⟨master,deployment,1#u64,ZeroDigest11,ZeroDigest11,1#u32,1#u32,destination,ZeroDigest11⟩

theorem checkpoint_request_bindings19
    (master deployment destination : Array U8 32#usize) (bump : U8) :
    let c := CheckpointValue19 master deployment bump
    let p := WithdrawalValue19 master deployment destination
    c.master = p.pool ∧ c.deployment_domain = p.deployment_domain ∧
    c.checkpoint_sequence = p.anchor_sequence ∧ c.global_root = p.anchor_root ∧
    (∀ n ∈ c.lane_sequences.val, n.val ≤ 1048576) := by
  dsimp [CheckpointValue19,WithdrawalValue19]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro n member
  simp only [Array.repeat_val,List.mem_replicate] at member
  rcases member with ⟨_,rfl⟩
  decide

/-- The checkpoint codec selects the image before any SDK observation.
Its CREATE uses this same checkpoint's sequence and stored bump. -/
theorem checkpoint_image_relative19
    (codec : CheckpointCodecGoal18) (fixed : Fixed10)
    (pool master : solana_pubkey.Pubkey) (raw : solana_account_info.AccountInfo)
    (masterBytes deployment destination : Array U8 32#usize) (bump : U8)
    (nonzeroMaster : NonzeroBytes18 masterBytes) (nonzeroDeployment : NonzeroBytes18 deployment) :
    let c := CheckpointValue19 masterBytes deployment bump
    let p := WithdrawalValue19 masterBytes deployment destination
    ∃ image : Array U8 192#usize,
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok image) ∧
      c.master = p.pool ∧ c.deployment_domain = p.deployment_domain ∧
      c.checkpoint_sequence = p.anchor_sequence ∧ c.global_root = p.anchor_root ∧
      ∀ guard release, ObsCheckpoint19 pool master (CheckpointInfo19 pool raw) c image guard release →
        pair_forest.decode_terminal_checkpoint_box_v1 pool master (CheckpointInfo19 pool raw) = .ok (.Ok c) := by
  dsimp only
  have bindings := checkpoint_request_bindings19 masterBytes deployment destination bump
  obtain ⟨image,encoded,decoded⟩ := codec fixed.2.2.2.2.1
    (CheckpointValue19 masterBytes deployment bump) nonzeroMaster nonzeroDeployment zero_canonical11 bindings.2.2.2.2
  exact ⟨image,encoded,bindings.1,bindings.2.1,bindings.2.2.1,bindings.2.2.2.1,
    fun guard release obs => checkpoint_from_image19 pool master raw _ image fixed guard release decoded obs⟩

#print axioms checkpoint_from_image19
#print axioms checkpoint_request_bindings19
#print axioms checkpoint_image_relative19
end AspisRefine.BorrowFix19
end
```

## docs/research/future-version/lean/refine/AspisWithdrawLane19.lean

Source SHA256: `5b7602c382da864dc98ee80502636f4189a6743e25236d0fe1af9beee64aeb9d`.

- 19: `InvariantFrontierGoal19`
- 30: `invariant_lane_image19`
- 75: `terminal_lane_boundary19`

```lean
import AspisWithdrawCheckpoint19
import AspisPoolHashEntry3
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle

/-- New plain computation target for the invariant parser's frontier loop.
Its arguments are bytes, integers and field arrays; there is no SDK input. -/
def InvariantFrontierGoal19 : Prop :=
  ∀ (tree : Tree12) (empty : EmptyRoots12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty →
    CanonicalNodes12 tree.frontier → FrontierShape12 tree.next_leaf_index tree.frontier empty →
    pair_forest.decode_lane_bytes_from_program_invariant_v1_loop
      (Array.to_slice (treeImage3 tree)) tree.next_leaf_index
      (Array.repeat 20#usize (Array.repeat 8#usize aspis_core.field.M31.ZERO)) 0#u8 0#usize =
      .ok (tree.frontier,0#u8)

/-- All byte/header facts reuse the POOL-HASH symbolic image theorems.
Only the different invariant frontier loop remains a named Closed target. -/
theorem invariant_lane_image19 (target : InvariantFrontierGoal19)
    (fixed : Fixed10) (master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) (empty : EmptyRoots12)
    (nonzero : NonzeroBytes18 masterBytes) (laneRange : laneId.val < 8)
    (indexPositive : 0 < tree.next_leaf_index.val) (indexRange : tree.next_leaf_index.val ≤ 1048576)
    (canonical : CanonicalWords11 tree.root) (nodes : CanonicalNodes12 tree.frontier)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (keyBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes) :
    pair_forest.decode_lane_bytes_from_program_invariant_v1
      (Array.to_slice (laneBytes3 masterBytes laneId bump tree)) master laneId bump =
      .ok (.Ok ⟨bump,masterBytes,laneId,tree⟩) := by
  change masterBytes.val ≠ List.replicate 32 (0#u8) at nonzero
  have row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe := fixed.2.2.2.2.1
  obtain ⟨magic,version,lane,count,depth,format,masterRead,reserved,bumpRead,treeRead⟩ :=
    lane_parts3 masterBytes laneId bump tree
  obtain ⟨treeMagic,treeVersion,treeDepth,hash,encoding,index,root⟩ := tree_parts3 tree
  have loopOk := target tree empty emptyOk nodes shape
  have zero : ¬tree.next_leaf_index = 0#u64 := by scalar_tac
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1
  simp only [array_len12,lane_size12,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false]
  simp only [magic,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    version,POOL_V1_PAIR_FOREST_LANE_VERSION,bne_self_eq_false]
  unfold POOL_V1_PAIR_FOREST_LANE_COUNT aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
  simp only [lane,lift,bind_ok,lane_id_guard3 laneId laneRange,ite_false,
    count,cast8_3,depth,cast20_3,bne_self_eq_false,Bool.false_eq_true]
  simp only [format,binding_success3,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    reserved,zero_byte_scan3,masterRead,copy_array_slice10,core.result.Result.unwrap,
    nonzero_compare3 masterBytes nonzero,keyBytes,
    core.array.equality.PartialEqArray.ne,byte_array_eq3,
    decide_true,bind_ok,
    bumpRead,bne_self_eq_false,lift,bind_ok]
  unfold POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES
  simp only [treeRead,treeMagic,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    treeVersion,POOL_V1_TREE_STATE_VERSION,treeDepth,cast20_3,bne_self_eq_false,
    hash,aspis_statement.pool_v1.format.POOL_V1_TREE_HASH_VERSION,
    encoding,aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,lift,bind_ok]
  simp only [index,copy_array_slice10,core.result.Result.unwrap,u64_bytes_roundtrip,lift,bind_ok,
    pair_capacity_value3,lane_index_guard3 tree indexRange,ite_false,root,shared_array_slice2,
    decode_encoded2 tree.root canonical,loopOk,zero,bumpRead]
  all_goals simp [-List.reduceReplicate,reserved,page_zero3,nonzero_compare3 masterBytes nonzero,
    byte_array_eq3,NonzeroBytes18,Array.repeat_val,nonzero,bind_ok]

/-- Stored-bump lane account boundary. Both borrows reuse exactly one guard
and one old image; no new opaque observation for an Aspis helper is used. -/
theorem terminal_lane_boundary19 (target : InvariantFrontierGoal19) (fixed : Fixed10)
    (pool master : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (masterBytes : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) (empty : EmptyRoots12)
    (nonzero : NonzeroBytes18 masterBytes) (laneRange : laneId.val < 8)
    (indexPositive : 0 < tree.next_leaf_index.val) (indexRange : tree.next_leaf_index.val ≤ 1048576)
    (canonical : CanonicalWords11 tree.root) (nodes : CanonicalNodes12 tree.frontier)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (owner : info.owner = pool) (writable : info.is_writable = true)
    (signer : info.is_signer = false) (executable : info.executable = false)
    (guard : Guard14) (release : Release14)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard =
      .ok (Array.to_slice (laneBytes3 masterBytes laneId bump tree)))
    (keyBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (pda : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes laneId bump) pool = .ok (.Ok info.key)) :
    pair_forest.decode_terminal_lane_box_v1 pool master laneId info =
      .ok (.Ok ⟨bump,masterBytes,laneId,tree⟩) := by
  have decoded := invariant_lane_image19 target fixed master masterBytes laneId bump tree empty
    nonzero laneRange indexPositive indexRange canonical nodes shape emptyOk keyBytes
  have bumpRead := (lane_parts3 masterBytes laneId bump tree).2.2.2.2.2.2.2.2.1
  have eqRow := fixed.1
  have asRef := fixed.2.2.2.2.2.2.2.2.1 master masterBytes keyBytes
  have combinator := fixed.2.2.2.2.2.1
  have optionRow := fixed.2.2.2.2.2.2.2.1.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  have rangeNat : ¬8 ≤ laneId.val := by omega
  simp only [LaneSeeds13] at pda
  simp [pair_forest.decode_terminal_lane_box_v1,pair_forest.decode_lane_account_from_program_invariant_v1,
    history.require_program_account,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,
    core.cmp.PartialEq.ne.trait_default,owner,writable,signer,executable,eqRow,
    pair_forest.stored_lane_bump,borrow,read,array_len12,lane_size12,bumpRead,
    pair_forest.lane_address_matches,POOL_V1_PAIR_FOREST_LANE_COUNT,rangeNat,asRef,
    registry.stored_bump_address_matches,pda,combinator,optionRow,decoded,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms InvariantFrontierGoal19
#print axioms invariant_lane_image19
#print axioms terminal_lane_boundary19
end AspisRefine.BorrowFix19
end
```

## docs/research/future-version/lean/refine/AspisWithdrawLoad19.lean

Source SHA256: `f2954233f202fdc501831112e27ad0316164750eec3f58be4bde8ddd75d1fa9d`.

- 18: `Accounts19`
- 27: `ClosedLoad19`
- 30: `ObsLoad19`
- 49: `initial_tree19`
- 74: `request_accounts19`
- 122: `load_relative19`

```lean
import AspisWithdrawLane19
import AspisDepositRelativeWitness15
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle

/-- One supplied 17-role tuple; keys and opaque cells are preserved. -/
def Accounts19 (pool token loader system : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (i : Fin 17) : solana_account_info.AccountInfo :=
  { raw i with
    owner := if i.val ≤ 4 then pool else if i.val = 11 ∨ i.val = 12 ∨ i.val = 13 then token
      else if i.val = 14 then system else if i.val = 6 ∨ i.val = 9 ∨ i.val = 15 then loader else (raw i).owner
    is_signer := i.val = 5
    is_writable := i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 12 ∨ i.val = 13
    executable := i.val = 6 ∨ i.val = 9 ∨ i.val = 15 }

def ClosedLoad19 : Prop :=
  WithdrawalRequestBoundedGoal18 ∧ HintSplitGoal18 ∧ CheckpointCodecGoal18 ∧ InvariantFrontierGoal19

def ObsLoad19 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (programBytes checkpointBytes : Array U8 32#usize) (inputs : pair_forest.TerminalInputsV1)
    (masterImage : Array U8 384#usize) (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 0) = .ok (.Ok (g 0),r 0) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 0) = .ok (Array.to_slice masterImage) ∧
  solana_pubkey.Pubkey.to_bytes (a 0).key = .ok inputs.master.identity.pool ∧
  solana_pubkey.Pubkey.create_program_address
    (MasterSeeds12 inputs.master.identity.asset_mint inputs.master.bump) pool = .ok (.Ok (a 0).key) ∧
  ObsCheckpoint19 pool (a 0).key (a 1) inputs.checkpoint checkpointImage (g 1) (r 1) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok (g 2),r 2) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 2) = .ok (Array.to_slice laneImage) ∧
  solana_pubkey.Pubkey.create_program_address
    (LaneSeeds13 inputs.lane.master inputs.lane.lane_id inputs.lane.bump) pool = .ok (.Ok (a 2).key) ∧
  solana_pubkey.Pubkey.to_bytes pool = .ok programBytes ∧
  solana_pubkey.Pubkey.to_bytes (a 1).key = .ok checkpointBytes

/-- POOL-HASH first append reused on the emitted empty table, with the
validation fact exposed for the new invariant decoder. No root is evaluated. -/
theorem initial_tree19 : ∃ (empty : EmptyRoots12) (tree : Tree12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧ tree.next_leaf_index = 1#u64 ∧
    CanonicalWords11 tree.root ∧ CanonicalNodes12 tree.frontier ∧
    FrontierShape12 tree.next_leaf_index tree.frontier empty ∧
    IncrementalMerkleTreeV1.validate_with_empty_roots tree empty = .ok (.Ok ()) := by
  obtain ⟨empty,emptySuccess,emptyCanonical⟩ := empty_roots_success
  let frontier : Frontier12 := Array.make 20#usize (empty.val.take 20) (by simp)
  have fc : CanonicalNodes12 frontier := by
    intro x hx
    exact emptyCanonical x (List.mem_of_mem_take (by simpa only [frontier,Array.make_val] using hx))
  have fs : FrontierShape12 (0#u64) frontier empty := by
    intro i _
    simp [frontier,show i.val < 20 from i.isLt]
  obtain ⟨root,append,appendSuccess,rootCanonical,frontierCanonical,reconstruction⟩ :=
    first_append3 ZeroDigest11 ZeroDigest11 frontier empty fc emptyCanonical zero_canonical11
  let tree : Tree12 := ⟨1#u64,root,Aeneas.Std.Array.set frontier (0#usize) ZeroDigest11⟩
  have shape : FrontierShape12 tree.next_leaf_index tree.frontier empty :=
    first_frontier_shape3 frontier empty ZeroDigest11 fs
  have reconstructed : IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level tree empty (0#usize) = .ok (.Ok root) :=
    (reconstruct_root_irrelevant3 (1#u64) root ZeroDigest11 tree.frontier empty (0#usize)).trans reconstruction
  have valid := validate_reconstructed3 tree.next_leaf_index root tree.frontier empty
    (by scalar_tac) (by scalar_tac) shape reconstructed
  exact ⟨empty,tree,emptySuccess,rfl,rootCanonical,frontierCanonical,shape,valid⟩

/-- Successful request/account binding for this exact Withdrawal value. -/
theorem request_accounts19 (fixed : Fixed10)
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (program masterBytes mint tokenBytes deployment registry authority binding checkpointBytes destination profile release : Array U8 32#usize)
    (masterBump laneBump checkpointBump laneId : U8) (tree : Tree12)
    (laneRange : laneId.val < 8) (checkpointNonzero : NonzeroBytes18 checkpointBytes)
    (destinationNonzero : NonzeroBytes18 destination)
    (laneOk : pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok laneId))
    (programOk : solana_pubkey.Pubkey.to_bytes pool = .ok program)
    (masterOk : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (checkpointOk : solana_pubkey.Pubkey.to_bytes (a 1).key = .ok checkpointBytes)
    (pda : solana_pubkey.Pubkey.create_program_address (LaneSeeds13 masterBytes laneId laneBump) pool = .ok (.Ok (a 2).key)) :
    pair_forest.validate_pair_forest_request_accounts_v1 pool (a 0) (a 1) (a 2)
      (MasterValue12 masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump)
      (CheckpointValue19 masterBytes deployment checkpointBump) ⟨laneBump,masterBytes,laneId,tree⟩
      ⟨profile,release,program,.Withdrawal (WithdrawalValue19 masterBytes deployment destination)⟩ = .ok (.Ok ()) := by
  have eqRow := fixed.1
  have combinator := fixed.2.2.2.2.2.1
  have asRef := fixed.2.2.2.2.2.2.2.2.1 (a 0).key masterBytes masterOk
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  have mask := initialized13 laneId laneRange
  have shiftNonzero : U8.wrapping_shl (1#u8) (core.convert.num.FromU32U8.from laneId) ≠ 0#u8 := by simpa using mask
  have scalarSelf : core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      (1#u32) (1#u32) = .ok false := by
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]
  have range : ¬8 ≤ laneId.val := by omega
  simp only [LaneSeeds13] at pda
  change checkpointBytes.val ≠ List.replicate 32 (0#u8) at checkpointNonzero
  change destination.val ≠ List.replicate 32 (0#u8) at destinationNonzero
  simp [-List.reduceReplicate,pair_forest.validate_pair_forest_request_accounts_v1,
    MasterValue12,CheckpointValue19,WithdrawalValue19,programOk,masterOk,checkpointOk,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Insts.CoreCmpPartialEqPoolV1TransitionKind.eq,
    laneOk,pair_forest.lane_address_matches,POOL_V1_PAIR_FOREST_LANE_COUNT,range,asRef,
    AspisX2.registry.stored_bump_address_matches,pda,combinator,eqRow,mask,
    AspisX2.registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
    AspisX2.registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
    scalarSelf,
    shiftNonzero,core.array.equality.PartialEqArray.ne,byte_array_eq3,field_array_eq3,
    checkpointNonzero,destinationNonzero,Array.repeat_val,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    lift,bind_tc_eq]

/-- The complete load is joined on one normalized 17-account tuple.
Images are selected from encoder results before Obs; checkpoint and request
bindings are shared by construction. -/
theorem load_relative19
    (pool token loader system : solana_pubkey.Pubkey) (raw : Fin 17 → solana_account_info.AccountInfo)
    (program masterBytes mint tokenBytes deployment registry authority binding checkpointBytes destination profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (fixed : Fixed10) (closed : ClosedLoad19)
    (nonzero : ∀ b ∈ [program,masterBytes,mint,tokenBytes,deployment,registry,authority,binding,checkpointBytes,destination,profile,release],
      NonzeroBytes18 b) :
    let a := Accounts19 pool token loader system raw
    ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (masterImage : Array U8 384#usize)
      (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.TerminalInputsV1),
    inputs.request = ⟨profile,release,program,.Withdrawal (WithdrawalValue19 masterBytes deployment destination)⟩ ∧
    inputs.master = MasterValue12 masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump ∧
    inputs.checkpoint = CheckpointValue19 masterBytes deployment checkpointBump ∧
    inputs.lane.master = masterBytes ∧
    inputs.lane.tree.next_leaf_index = 1#u64 ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
    ∀ g r, ObsLoad19 pool a program checkpointBytes inputs masterImage checkpointImage laneImage g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) := by
  dsimp only
  let a := Accounts19 pool token loader system raw
  obtain ⟨requestTarget,hintTarget,checkpointTarget,frontierTarget⟩ := closed
  have nz (b) (member : b ∈ [program,masterBytes,mint,tokenBytes,deployment,registry,authority,binding,checkpointBytes,destination,profile,release]) := nonzero b member
  have publicDomain : PublicDomain18 (WithdrawalValue19 masterBytes deployment destination) := by
    change NonzeroBytes18 masterBytes ∧ NonzeroBytes18 deployment ∧ NonzeroBytes18 destination ∧
      (1#u32).val < 2147483647 ∧ CanonicalWords11 ZeroDigest11 ∧ CanonicalWords11 ZeroDigest11 ∧
      CanonicalWords11 ZeroDigest11 ∧ 0 < (1#u32).val ∧ (1#u32).val < 1073741824
    exact ⟨nz _ (by simp),nz _ (by simp),nz _ (by simp),by decide,zero_canonical11,
      zero_canonical11,zero_canonical11,by decide,by decide⟩
  obtain ⟨requestImage,requestEncoded,requestDecoded⟩ := requestTarget fixed.2.2.2.2.1
    profile release program (WithdrawalValue19 masterBytes deployment destination)
    (nz _ (by simp)) (nz _ (by simp)) (nz _ (by simp)) publicDomain (by change (1#u64).val ≤ 1048576; decide)
  obtain ⟨wire,wireBytes,splitOk⟩ := hintTarget requestImage hints
  obtain ⟨masterImage,masterEncoded,masterDecoded⟩ := AspisRefine.BorrowFix15.closed_targets15.1 fixed.2.2.2.2.1
    masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto) (by decide)
  have cpBindings := checkpoint_request_bindings19 masterBytes deployment destination checkpointBump
  obtain ⟨checkpointImage,checkpointEncoded,checkpointDecoded⟩ := checkpointTarget fixed.2.2.2.2.1
    (CheckpointValue19 masterBytes deployment checkpointBump) (nz masterBytes (by simp)) (nz deployment (by simp)) zero_canonical11 cpBindings.2.2.2.2
  obtain ⟨laneId,laneOk,laneRange⟩ := deposit_lane_success ZeroDigest11 zero_canonical11
  have outputOk : pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok laneId) := laneOk
  obtain ⟨empty,tree,emptyOk,indexOne,canonical,nodes,shape,valid⟩ := initial_tree19
  let laneImage := laneBytes3 masterBytes laneId laneBump tree
  let master := MasterValue12 masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump
  let checkpoint := CheckpointValue19 masterBytes deployment checkpointBump
  let inputs : pair_forest.TerminalInputsV1 :=
    ⟨⟨profile,release,program,.Withdrawal (WithdrawalValue19 masterBytes deployment destination)⟩,
      hints,master,checkpoint,⟨laneBump,masterBytes,laneId,tree⟩,laneId,true⟩
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,rfl,rfl,rfl,rfl,indexOne,wireBytes,checkpointEncoded,?_⟩
  intro g r obs
  obtain ⟨borrowM,readM,masterBytesOk,pdaM,checkpointObs,borrowL,readL,pdaL,programOk,checkpointBytesOk⟩ := obs
  have normalM : MasterInfo12 (a 0) pool = a 0 := by simp [a,Accounts19,MasterInfo12]
  have masterSuccess := terminal_master_from_image12 pool (a 0) master masterImage fixed (g 0) (r 0)
    (by simpa only [normalM] using borrowM) readM masterDecoded masterBytesOk pdaM
  rw [normalM] at masterSuccess
  have normalC : CheckpointInfo19 pool (a 1) = a 1 := by simp [a,Accounts19,CheckpointInfo19,MasterInfo12]
  have checkpointSuccess := checkpoint_from_image19 pool (a 0).key (a 1) checkpoint checkpointImage fixed (g 1) (r 1)
    checkpointDecoded (by simpa only [normalC] using checkpointObs)
  rw [normalC] at checkpointSuccess
  have laneSuccess := terminal_lane_boundary19 frontierTarget fixed pool (a 0).key (a 2)
    masterBytes laneId laneBump tree empty (nz _ (by simp)) laneRange
    (by rw [indexOne]; decide) (by rw [indexOne]; decide) canonical nodes shape emptyOk
    (by simp [a,Accounts19]) (by simp [a,Accounts19]) (by simp [a,Accounts19]) (by simp [a,Accounts19])
    (g 2) (r 2) borrowL readL masterBytesOk pdaL
  have accountsOk := request_accounts19 fixed pool a program masterBytes mint tokenBytes deployment registry authority binding
    checkpointBytes destination profile release masterBump laneBump checkpointBump laneId tree laneRange
    (nz _ (by simp)) (nz _ (by simp)) outputOk programOk masterBytesOk checkpointBytesOk pdaL
  dsimp only [a] at masterSuccess checkpointSuccess laneSuccess
  dsimp only [a,WithdrawalValue19] at accountsOk
  simp [pair_forest.load_terminal_inputs_v1,Entry18,Slice.index_usize,Slice.len,core.slice.Slice.is_empty,
    splitOk,pair_forest.decode_terminal_request_box_v1,requestDecoded,
    masterSuccess,checkpointSuccess,laneSuccess,accountsOk,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier,
    outputOk,WithdrawalValue19,inputs,master,checkpoint,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms initial_tree19
#print axioms request_accounts19
#print axioms load_relative19
end AspisRefine.BorrowFix19
end
```

## docs/research/future-version/lean/refine/AspisWithdrawLoadConsistency19.lean

Source SHA256: `67e5b20ace528b223cfe4d154c159893890b3be79494015e0494b2cb937c3929`.

- 13: `LoadReadSites19`
- 14: `Key19`
- 20: `KeyConsistent19`
- 26: `select_key_table19`
- 41: `LoadCreateSeeds19`
- 46: `load_create_seeds_injective19`
- 58: `ObsLoadConsistent19`
- 73: `load_observations_consistent19`
- 92: `PrepareBoundary19`

```lean
import AspisWithdrawLoad19
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

/-- These sites are the complete load prefix: the lane borrow occurs twice. -/
def LoadReadSites19 : List (Fin 17) := [0,1,2,2]
def Key19 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (i : Fin 18) : solana_pubkey.Pubkey :=
  if h : i.val < 17 then (a ⟨i.val,h⟩).key else pool

/-- Exact finite key equations and their inverse/as_ref consistency.
Repeated master bytes are represented explicitly in the load site list. -/
def KeyConsistent19 (keys : Fin 18 → solana_pubkey.Pubkey) (bytes : Fin 18 → Array U8 32#usize) : Prop :=
  Functional13 (Assignments14 [0,0,0,1,17] keys (fun i => Result.ok (bytes i))) ∧
  Functional13 (Assignments14 [0,1,2,11,13,15,17] bytes (fun i => Result.ok (keys i))) ∧
  Functional13 (Assignments14 [0,0] keys (fun i => Result.ok (Array.to_slice (bytes i)))) ∧
  (∀ i j, bytes i = bytes j → keys i = keys j)

theorem select_key_table19 (row : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (total : PubkeyBytesTotality14) (keys : Fin 18 → solana_pubkey.Pubkey) :
    ∃ bytes : Fin 18 → Array U8 32#usize,
      (∀ i, solana_pubkey.Pubkey.to_bytes (keys i) = .ok (bytes i)) ∧ KeyConsistent19 keys bytes := by
  choose bytes returned using fun i => total (keys i)
  have byteSame : ∀ i j, keys i = keys j → bytes i = bytes j := by
    intro i j equal
    exact Result.ok_injective ((returned i).symm.trans (equal ▸ returned j))
  have keySame : ∀ i j, bytes i = bytes j → keys i = keys j := by
    intro i j equal
    exact key_bytes_injective14 row (keys i) (keys j) (bytes i) (returned i) (by rw [equal]; exact returned j)
  exact ⟨bytes,returned,assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h)),
    assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (keySame i j h)),
    assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h)),keySame⟩

def LoadCreateSeeds19 (inputs : pair_forest.TerminalInputsV1) (i : Fin 3) : Slice (Slice U8) :=
  if i = 0 then MasterSeeds12 inputs.master.identity.asset_mint inputs.master.bump
  else if i = 1 then CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump
  else LaneSeeds13 inputs.lane.master inputs.lane.lane_id inputs.lane.bump

theorem load_create_seeds_injective19 (inputs : pair_forest.TerminalInputsV1) :
    Function.Injective (LoadCreateSeeds19 inputs) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [LoadCreateSeeds19,MasterSeeds12,CheckpointSeeds19,LaneSeeds13,
    pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
    pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,Array.to_slice,Array.make_val] at heads

/-- Independent finite check for exactly ObsLoad19. It includes carried
cells and inverse key bytes, the cross-call relations used by that prefix.
It is deliberately named for the prefix and asserts no whole-handler check. -/
def ObsLoadConsistent19 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (bytes : Fin 18 → Array U8 32#usize) (images : Fin 17 → Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  Functional13 (Assignments14 LoadReadSites19 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 LoadReadSites19 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 LoadReadSites19 (fun i => (a i).data) images) ∧
  (∀ i ∈ LoadReadSites19, Cells18 a images (a i).data = images i) ∧
  KeyConsistent19 (Key19 pool a) bytes ∧
  Functional13 (Assignments14 [0,1,2] (fun i => (LoadCreateSeeds19 inputs i,pool))
    (fun i => Result.ok (core.result.Result.Ok ((a ⟨i.val,by omega⟩).key) :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  inputs.master.identity.pool = bytes 0 ∧ inputs.master.identity.asset_mint = bytes 11 ∧
  inputs.checkpoint.master = bytes 0 ∧ inputs.lane.master = bytes 0

theorem load_observations_consistent19
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (bytes : Fin 18 → Array U8 32#usize) (images : Fin 17 → Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (keyTable : KeyConsistent19 (Key19 pool a) bytes)
    (master : inputs.master.identity.pool = bytes 0) (mint : inputs.master.identity.asset_mint = bytes 11)
    (checkpoint : inputs.checkpoint.master = bytes 0) (lane : inputs.lane.master = bytes 0) :
    ObsLoadConsistent19 pool a bytes images inputs g r := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  refine ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,fun i _ => cells_at18 a images handles i,
    keyTable,assignments_functional14 _ _ _ ?_,master,mint,checkpoint,lane⟩
  intro i j equal
  exact load_create_seeds_injective19 inputs (congrArg Prod.fst equal)

/-- This would be the next stage of the requested witness, not a Closed
computation target and not an assumed SDK row. -/
def PrepareBoundary19 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) : Prop :=
  ∃ header marker plan,
    marker.preparation = nullifier.NullifierMarkerPreparationV1.PopulateProgramOwnedZeroed ∧
    pair_forest.prepare_terminal_marker_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (Layout18 header,marker,some plan,none),runtime)

#print axioms select_key_table19
#print axioms load_create_seeds_injective19
#print axioms load_observations_consistent19
#print axioms PrepareBoundary19
end AspisRefine.BorrowFix19
end
```

## docs/research/future-version/lean/refine/AspisWithdrawNextBoundary19.lean

Source SHA256: `b62681c984e13e9714269fccca5cce8385d3997f297ebe5b2927a3de2a461eea`.

- 15: `preparation_requires_layout19`
- 34: `locations_one_two19`
- 51: `layout_requires_page19`

```lean
import AspisWithdrawRelativeLoad19
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

open AspisRefine.PoolHash2 AspisRefine.PoolHash3

/-- Necessary first stage inside marker preparation. -/
theorem preparation_requires_layout19
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (prepared : pair_forest.PairForestSpendLayoutV1 × nullifier.PlannedPairForestNullifierMarkerV1 ×
      Option vault.LegacyWithdrawalTransferPlanV1 × Option Usize)
    (success : pair_forest.prepare_terminal_marker_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pool (Entry18 a) inputs rent runtime = .ok (.Ok prepared,runtimeOut)) :
    ∃ layout, pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a)
      inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.prepare_terminal_marker_v1 at success
  simp only [at0,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at success
  accepted_steps success
  all_goals first | exact ⟨_,by assumption⟩ | simp_all [core.convert.FromSame.from,bind_ok]

/-- Pure locations specialized through the existing POOL-HASH theorem. -/
theorem locations_one_two19 :
    aspis_statement.pool_v1.root_history.root_history_location (1#u64) = .ok ⟨0#u64,1#u16⟩ ∧
    aspis_statement.pool_v1.root_history.root_history_location (2#u64) = .ok ⟨0#u64,2#u16⟩ := by
  constructor
  · obtain ⟨loc,observed,page,slot⟩ := root_location_success (1#u64)
    have hp : loc.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using page
    have hs : loc.slot = 1#u16 := by apply UScalar.eq_of_val_eq; simpa using slot
    have same : loc = ⟨0#u64,1#u16⟩ := by cases loc; simp_all
    simpa only [same] using observed
  · obtain ⟨loc,observed,page,slot⟩ := root_location_success (2#u64)
    have hp : loc.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using page
    have hs : loc.slot = 2#u16 := by apply UScalar.eq_of_val_eq; simpa using slot
    have same : loc = ⟨0#u64,2#u16⟩ := by cases loc; simp_all
    simpa only [same] using observed

/-- The new load's positive index fixes the SamePage branch before marker
or registry work. This gives the exact still-unjoined primitive page site. -/
theorem layout_requires_page19
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (indexOne : inputs.lane.tree.next_leaf_index = 1#u64)
    (success : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a)
      inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout)) :
    ∃ header, pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true
      (some inputs.hints.current_page) = .ok (.Ok header) := by
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at3 : Slice.index_usize (Entry18 a) 3#usize = .ok (a 3) := by simp [Entry18,Slice.index_usize]
  have width : Slice.len (Entry18 a) = 17#usize := by apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  have next : U64.wrapping_add (1#u64) (1#u64) = 2#u64 := by decide
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at success
  simp only [pair_capacity_value3,indexOne,width,at2,at3,next,locations_one_two19.1,locations_one_two19.2,
    lift,bind_ok] at success
  norm_num only [ge_iff_le,UScalar.le_equiv,UScalar.ofNatCore_val_eq,
    Nat.reduceLT,ite_false,ite_true] at success
  accepted_steps success
  all_goals exact ⟨_,by assumption⟩

#print axioms preparation_requires_layout19
#print axioms locations_one_two19
#print axioms layout_requires_page19
end AspisRefine.BorrowFix19
end
```

## docs/research/future-version/lean/refine/AspisWithdrawRelativeLoad19.lean

Source SHA256: `65e119e2fe168a181b7b93ebf5fe38a9f235320b4b5f769366caed33b5f48a50`.

- 12: `LoadImages19`
- 19: `relative_load_and_consistent19`
- 70: `SamePageLayoutBoundary19`

```lean
import AspisWithdrawLoadConsistency19
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

def LoadImages19 (background : Fin 17 → Slice U8) (m : Array U8 384#usize) (c : Array U8 192#usize) (l : Array U8 768#usize)
    (i : Fin 17) : Slice U8 :=
  if i = 0 then Array.to_slice m else if i = 1 then Array.to_slice c
  else if i = 2 then Array.to_slice l else background i

/-- One checked load witness. The independent finite check precedes Obs.
The whole handler and WithdrawAntecedent18 are not conclusions. -/
theorem relative_load_and_consistent19
    (pool token loader system : solana_pubkey.Pubkey) (raw : Fin 17 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (unique : Function.Injective (fun i => (raw i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) :
    let a := Accounts19 pool token loader system raw
    ∃ bytes : Fin 18 → Array U8 32#usize,
      (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
      ∀ closed : ClosedLoad19,
      (∀ b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release],
        NonzeroBytes18 b) →
      ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (masterImage : Array U8 384#usize)
        (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
        (inputs : pair_forest.TerminalInputsV1),
      inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ ∧
      inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding (1#u32) masterBump ∧
      inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
      inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
      wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
      let images := LoadImages19 background masterImage checkpointImage laneImage
      ObsLoadConsistent19 pool a bytes images inputs g r ∧
      (∀ i, Cells18 a images (a i).data = images i) ∧
      (ObsLoad19 pool a (bytes 17) (bytes 1) inputs masterImage checkpointImage laneImage g r →
        pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs)) := by
  dsimp only
  let a := Accounts19 pool token loader system raw
  obtain ⟨bytes,returned,checked⟩ := select_key_table19 fixed.2.1 total (Key19 pool a)
  refine ⟨bytes,returned,?_⟩
  intro closed nonzero
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,laneMaster,
    indexOne,wireBytes,checkpointEncoded,load⟩ := load_relative19 pool token loader system raw
      (bytes 17) (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding
      (bytes 1) (bytes 13) profile release masterBump checkpointBump laneBump hints fixed closed nonzero
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have uniqueA : Function.Injective (fun i => (a i).key) := unique
  have handlesA : Function.Injective (fun i => (a i).data) := handles
  let images := LoadImages19 background masterImage checkpointImage laneImage
  exact ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,wireBytes,checkpointEncoded,
    load_observations_consistent19 pool a bytes images inputs g r uniqueA guards handlesA checked master mint checkpoint laneMaster,
    cells_at18 a images handlesA,load g r⟩

/-- The next unmet stage is an environment composition, excluded from Closed.
A successful load alone asserts no page selection or marker preparation. -/
def SamePageLayoutBoundary19 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) : Prop :=
  ∃ header, pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.hints =
    .ok (.Ok (Layout18 header))

#print axioms relative_load_and_consistent19
#print axioms SamePageLayoutBoundary19
end AspisRefine.BorrowFix19
end
```

