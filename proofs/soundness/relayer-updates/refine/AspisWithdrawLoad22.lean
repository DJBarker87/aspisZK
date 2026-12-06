import AspisTerminalFeeV2
import AspisWithdrawVerify22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle

theorem load_relative22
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
    inputs.lane.lane_id = inputs.output_lane ∧ inputs.lane.lane_id.val < 8 ∧
    CanonicalWords11 inputs.lane.tree.root ∧ CanonicalNodes12 inputs.lane.tree.frontier ∧
    (∃ header : Array U8 88#usize, ∃ tail : Array U8 672#usize,
      Array.to_slice laneImage = LaneCounter10 header tail) ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok inputs.output_lane) ∧
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request =
      .ok (.Ok requestImage) ∧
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
  have counter : ∃ header : Array U8 88#usize, ∃ tail : Array U8 672#usize,
      Array.to_slice laneImage = LaneCounter10 header tail := by
    exact lane_counter_image3 masterBytes laneId laneBump tree indexOne
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,rfl,rfl,rfl,rfl,indexOne,
    rfl,laneRange,canonical,nodes,counter,outputOk,requestEncoded,wireBytes,checkpointEncoded,?_⟩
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
  have accountsOk := request_accounts19 (delivery := delivery) (fee := fee) (payout := payout) fixed pool a program masterBytes mint tokenBytes deployment registry authority binding
    checkpointBytes destination profile release masterBump laneBump checkpointBump laneId tree laneRange
    (nz _ (by simp)) (nz _ (by simp)) outputOk programOk masterBytesOk checkpointBytesOk pdaL
  dsimp only [a] at masterSuccess checkpointSuccess laneSuccess
  dsimp only [a,WithdrawalValue19] at accountsOk
  have feeF := AspisRefine.Pool.FeeV2.terminal_fee_fields
    ⟨profile,release,program,.Withdrawal (WithdrawalValue19 masterBytes deployment destination delivery fee payout)⟩
  simp only [WithdrawalValue19] at feeF
  simp [value_limit19,feeF,pair_forest.load_terminal_inputs_v1,Entry18,Slice.index_usize,Slice.len,core.slice.Slice.is_empty,
    splitOk,pair_forest.decode_terminal_request_box_v1,requestDecoded,
    masterSuccess,checkpointSuccess,laneSuccess,accountsOk,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier,
    outputOk,WithdrawalValue19,inputs,master,checkpoint,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]
  all_goals exact feeShape.1

#print axioms load_relative22
end AspisRefine.BorrowFix22
end
