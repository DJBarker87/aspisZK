import AspisTerminalFeeV2
import AspisWithdrawLane19
import AspisDepositRelativeWitness15
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19

theorem value_limit19 : AspisX2.aspis_statement.spend.VALUE_LIMIT = Aeneas.Std.Result.ok (1073741824#u32) := by
  unfold AspisX2.aspis_statement.spend.VALUE_LIMIT
  first | rfl | decide | simp
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle

/-- One supplied 17-role tuple; keys and opaque cells are preserved. -/
def Accounts19 (pool token loader system : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (i : Fin 18) : solana_account_info.AccountInfo :=
  { raw i with
    owner := if i.val ≤ 4 then pool else if i.val = 11 ∨ i.val = 12 ∨ i.val = 13 then token
      else if i.val = 14 then system else if i.val = 6 ∨ i.val = 9 ∨ i.val = 15 then loader else (raw i).owner
    is_signer := i.val = 5
    is_writable := i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 12 ∨ i.val = 13
    executable := i.val = 6 ∨ i.val = 9 ∨ i.val = 15 }

def ClosedLoad19 : Prop :=
  WithdrawalRequestBoundedGoal18 ∧ HintSplitGoal18 ∧ CheckpointCodecGoal18 ∧ InvariantFrontierGoal19

def ObsLoad19 (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (programBytes checkpointBytes : Array U8 32#usize) (inputs : pair_forest.TerminalInputsV1)
    (masterImage : Array U8 384#usize) (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14) : Prop :=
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
    (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (program masterBytes mint tokenBytes deployment registry authority binding checkpointBytes destination profile release : Array U8 32#usize)
    (masterBump laneBump checkpointBump laneId : U8) (tree : Tree12)
    (laneRange : laneId.val < 8) (checkpointNonzero : NonzeroBytes18 checkpointBytes)
    (destinationNonzero : NonzeroBytes18 destination)
    (laneOk : pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok laneId))
    (programOk : solana_pubkey.Pubkey.to_bytes pool = .ok program)
    (masterOk : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (checkpointOk : solana_pubkey.Pubkey.to_bytes (a 1).key = .ok checkpointBytes)
    (pda : solana_pubkey.Pubkey.create_program_address (LaneSeeds13 masterBytes laneId laneBump) pool = .ok (.Ok (a 2).key))
    (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) (fee : U32 := 0#u32) (payout : Array U8 32#usize := Array.repeat 32#usize 0#u8) :
    pair_forest.validate_pair_forest_request_accounts_v1 pool (a 0) (a 1) (a 2)
      (MasterValue12 masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump)
      (CheckpointValue19 masterBytes deployment checkpointBump) ⟨laneBump,masterBytes,laneId,tree⟩
      ⟨profile,release,program,.Withdrawal (WithdrawalValue19 masterBytes deployment destination delivery fee payout)⟩ = .ok (.Ok ()) := by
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
  have feeF := AspisRefine.Pool.FeeV2.terminal_fee_fields
    ⟨profile,release,program,.Withdrawal (WithdrawalValue19 masterBytes deployment destination delivery fee payout)⟩
  simp [-List.reduceReplicate,value_limit19,feeF,pair_forest.validate_pair_forest_request_accounts_v1,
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
    (pool token loader system : solana_pubkey.Pubkey) (raw : Fin 18 → solana_account_info.AccountInfo)
    (program masterBytes mint tokenBytes deployment registry authority binding checkpointBytes destination profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (fixed : Fixed10) (closed : ClosedLoad19)
    (nonzero : ∀ b ∈ [program,masterBytes,mint,tokenBytes,deployment,registry,authority,binding,checkpointBytes,destination,profile,release],
      NonzeroBytes18 b) (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) (fee : U32 := 0#u32) (payout : Array U8 32#usize := Array.repeat 32#usize 0#u8) (feeShape : FeeShape19 fee payout := by first | assumption | exact feeShape_zero19) :
    let a := Accounts19 pool token loader system raw
    ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (masterImage : Array U8 384#usize)
      (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.TerminalInputsV1),
    inputs.request = ⟨profile,release,program,.Withdrawal (WithdrawalValue19 masterBytes deployment destination delivery fee payout)⟩ ∧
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
  have publicDomain : PublicDomain18 (WithdrawalValue19 masterBytes deployment destination delivery fee payout) := by
    change NonzeroBytes18 masterBytes ∧ NonzeroBytes18 deployment ∧ NonzeroBytes18 destination ∧
      (1#u32).val < 2147483647 ∧ CanonicalWords11 ZeroDigest11 ∧ CanonicalWords11 ZeroDigest11 ∧
      CanonicalWords11 ZeroDigest11 ∧ 0 < (1#u32).val ∧ (1#u32).val < 1073741824 ∧
      FeeDomain18 (WithdrawalValue19 masterBytes deployment destination delivery fee payout)
    exact ⟨nz _ (by simp),nz _ (by simp),nz _ (by simp),by decide,zero_canonical11,
      zero_canonical11,zero_canonical11,by decide,by decide,feeShape⟩
  obtain ⟨requestImage,requestEncoded,requestDecoded⟩ := requestTarget fixed.2.2.2.2.1
    profile release program (WithdrawalValue19 masterBytes deployment destination delivery fee payout)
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
    ⟨⟨profile,release,program,.Withdrawal (WithdrawalValue19 masterBytes deployment destination delivery fee payout)⟩,
      hints,master,checkpoint,⟨laneBump,masterBytes,laneId,tree⟩,laneId,true,(fee != 0#u32)⟩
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
    (nz _ (by simp)) (nz _ (by simp)) outputOk programOk masterBytesOk checkpointBytesOk pdaL delivery fee payout
  dsimp only [a] at masterSuccess checkpointSuccess laneSuccess
  dsimp only [a,WithdrawalValue19] at accountsOk
  simp [pair_forest.load_terminal_inputs_v1,Entry18,Slice.index_usize,Slice.len,core.slice.Slice.is_empty,
    splitOk,pair_forest.decode_terminal_request_box_v1,requestDecoded,value_limit19,feeShape.1,
    AspisRefine.Pool.FeeV2.terminal_fee_fields,
    masterSuccess,checkpointSuccess,laneSuccess,accountsOk,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier,
    outputOk,WithdrawalValue19,inputs,master,checkpoint,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]
  all_goals exact feeShape.1

#print axioms initial_tree19
#print axioms request_accounts19
#print axioms load_relative19
end AspisRefine.BorrowFix19
end
