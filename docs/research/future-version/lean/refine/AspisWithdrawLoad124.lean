import AspisWithdrawBase60
import AspisWithdrawLaneCounter52
import AspisWithdrawLoad22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

/-! Round 56, part 1c. `request_accounts53` and `load_relative54w` with the digests separated: anchor root `an`, nullifier `nu` (the lane the withdrawal reads is `pool_v1_pair_forest_output_lane_v1 n`),
change commitment `cm`, checkpoint root `gr`. The emitted request/account validation compares the checkpoint's `global_root` with the request's `anchor_root`; this is the one use of `hg : ckr = anr` (the first
statement of `request_accounts124`). Canonicality of `an`, `nu`, `cm`, `gr` is used where the request, the checkpoint and the lane routing are encoded. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix60
open AspisRefine.BorrowFix53
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix52
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle

/-- Successful request/account binding for this exact Withdrawal value. -/
theorem request_accounts124 (seq : U64) (lseq : Array U64 8#usize) (nx : U64) (mlast : Array U64 8#usize) (seqB : seq.val ≤ 1048576) (lseqB : ∀ n ∈ lseq.val, n.val ≤ 1048576) (nxNZ : nx ≠ 0#u64) (mlastB : ∀ n ∈ mlast.val, n.val ≤ 1048576) (masterCodec : MasterCodecGoal60) (anr nul chg ckr : Digest12) (hg : ckr = anr) (fixed : Fixed10)
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (program masterBytes mint tokenBytes deployment registry authority binding checkpointBytes destination profile release : Array U8 32#usize)
    (masterBump laneBump checkpointBump laneId : U8) (tree : Tree12)
    (laneRange : laneId.val < 8) (checkpointNonzero : NonzeroBytes18 checkpointBytes)
    (destinationNonzero : NonzeroBytes18 destination)
    (laneOk : pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok laneId))
    (programOk : solana_pubkey.Pubkey.to_bytes pool = .ok program)
    (masterOk : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (checkpointOk : solana_pubkey.Pubkey.to_bytes (a 1).key = .ok checkpointBytes)
    (pda : solana_pubkey.Pubkey.create_program_address (LaneSeeds13 masterBytes laneId laneBump) pool = .ok (.Ok (a 2).key)) :
    pair_forest.validate_pair_forest_request_accounts_v1 pool (a 0) (a 1) (a 2)
      (MasterValue60 masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump nx mlast )
      (CheckpointValue60 seq lseq ckr masterBytes deployment checkpointBump) ⟨laneBump,masterBytes,laneId,tree⟩
      ⟨profile,release,program,.Withdrawal (WithdrawalValue60 seq anr nul chg masterBytes deployment destination)⟩ = .ok (.Ok ()) := by
  subst ckr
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
    MasterValue60,CheckpointValue60,WithdrawalValue60,programOk,masterOk,checkpointOk,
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

/-- Round 54: `load_relative124` (AspisWithdrawLoad53.lean:69) with two more conjuncts, the encoder's result for the master and the lane image as `laneBytes3`. Round 52: `load_relative22` over a given lane tree (the tree of the lane after one deposit append: `next_leaf_index = 2`)
instead of `initial_tree19`. The tree enters as anr argument with exactly the properties `initial_tree19` supplied. -/
theorem load_relative124 (seq : U64) (lseq : Array U64 8#usize) (nx : U64) (mlast : Array U64 8#usize) (seqB : seq.val ≤ 1048576) (lseqB : ∀ n ∈ lseq.val, n.val ≤ 1048576) (nxNZ : nx ≠ 0#u64) (mlastB : ∀ n ∈ mlast.val, n.val ≤ 1048576) (masterCodec : MasterCodecGoal60) (anr nul chg ckr : Digest12) (hg : ckr = anr) (anrC : CanonicalWords11 anr) (nulC : CanonicalWords11 nul) (chgC : CanonicalWords11 chg) (ckrC : CanonicalWords11 ckr)
    (pool token loader system : solana_pubkey.Pubkey) (raw : Fin 17 → solana_account_info.AccountInfo)
    (program masterBytes mint tokenBytes deployment registry authority binding checkpointBytes destination profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (empty : EmptyRoots12) (tree : Tree12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) (indexTwo : tree.next_leaf_index = 2#u64)
    (canonical : CanonicalWords11 tree.root) (nodes : CanonicalNodes12 tree.frontier)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (fixed : Fixed10) (closed : ClosedLoad19)
    (nonzero : ∀ b ∈ [program,masterBytes,mint,tokenBytes,deployment,registry,authority,binding,checkpointBytes,destination,profile,release],
      NonzeroBytes18 b) :
    let a := Accounts19 pool token loader system raw
    ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (masterImage : Array U8 384#usize)
      (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.TerminalInputsV1),
    inputs.request = ⟨profile,release,program,.Withdrawal (WithdrawalValue60 seq anr nul chg masterBytes deployment destination)⟩ ∧
    inputs.master = MasterValue60 masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump nx mlast ∧
    inputs.checkpoint = CheckpointValue60 seq lseq ckr masterBytes deployment checkpointBump ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 (MasterValue60 masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump nx mlast ) = .ok (.Ok masterImage) ∧
    laneImage = laneBytes3 masterBytes inputs.lane.lane_id laneBump tree ∧
    inputs.lane.bump = laneBump ∧
    inputs.lane.master = masterBytes ∧
    inputs.lane.tree = tree ∧ inputs.lane.tree.next_leaf_index = 2#u64 ∧
    inputs.lane.lane_id = inputs.output_lane ∧ inputs.lane.lane_id.val < 8 ∧
    CanonicalWords11 inputs.lane.tree.root ∧ CanonicalNodes12 inputs.lane.tree.frontier ∧
    (∃ header : Array U8 88#usize, ∃ tail : Array U8 672#usize,
      Array.to_slice laneImage = LaneCounter52 header tail) ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok inputs.output_lane) ∧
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
  have publicDomain : PublicDomain18 (WithdrawalValue60 seq anr nul chg masterBytes deployment destination) := by
    change NonzeroBytes18 masterBytes ∧ NonzeroBytes18 deployment ∧ NonzeroBytes18 destination ∧
      (1#u32).val < 2147483647 ∧ CanonicalWords11 anr ∧ CanonicalWords11 nul ∧
      CanonicalWords11 chg ∧ 0 < (1#u32).val ∧ (1#u32).val < 1073741824
    exact ⟨nz _ (by simp),nz _ (by simp),nz _ (by simp),by decide,anrC,
      nulC,chgC,by decide,by decide⟩
  obtain ⟨requestImage,requestEncoded,requestDecoded⟩ := requestTarget fixed.2.2.2.2.1
    profile release program (WithdrawalValue60 seq anr nul chg masterBytes deployment destination)
    (nz _ (by simp)) (nz _ (by simp)) (nz _ (by simp)) publicDomain seqB
  obtain ⟨wire,wireBytes,splitOk⟩ := hintTarget requestImage hints
  obtain ⟨masterImage,masterEncoded,masterDecoded⟩ := masterCodec fixed.2.2.2.2.1
    masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump nx mlast
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto) (by decide) nxNZ mlastB
  have cpBindings := checkpoint_request_bindings60 seq lseq nx mlast seqB lseqB nxNZ mlastB masterCodec anr ckr hg masterBytes deployment destination checkpointBump nul chg
  obtain ⟨checkpointImage,checkpointEncoded,checkpointDecoded⟩ := checkpointTarget fixed.2.2.2.2.1
    (CheckpointValue60 seq lseq ckr masterBytes deployment checkpointBump) (nz masterBytes (by simp)) (nz deployment (by simp)) ckrC cpBindings.2.2.2.2
  obtain ⟨laneId,laneOk,laneRange⟩ := deposit_lane_success nul nulC
  have outputOk : pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok laneId) := laneOk
  let laneImage := laneBytes3 masterBytes laneId laneBump tree
  let master := MasterValue60 masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump nx mlast 
  let checkpoint := CheckpointValue60 seq lseq ckr masterBytes deployment checkpointBump
  let inputs : pair_forest.TerminalInputsV1 :=
    ⟨⟨profile,release,program,.Withdrawal (WithdrawalValue60 seq anr nul chg masterBytes deployment destination)⟩,
      hints,master,checkpoint,⟨laneBump,masterBytes,laneId,tree⟩,laneId,true⟩
  have counter : ∃ header : Array U8 88#usize, ∃ tail : Array U8 672#usize,
      Array.to_slice laneImage = LaneCounter52 header tail := by
    exact lane_counter_image52 masterBytes laneId laneBump tree indexTwo
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,rfl,rfl,rfl,masterEncoded,rfl,rfl,rfl,rfl,indexTwo,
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
    (by rw [indexTwo]; decide) (by rw [indexTwo]; decide) canonical nodes shape emptyOk
    (by simp [a,Accounts19]) (by simp [a,Accounts19]) (by simp [a,Accounts19]) (by simp [a,Accounts19])
    (g 2) (r 2) borrowL readL masterBytesOk pdaL
  have accountsOk := request_accounts124 seq lseq nx mlast seqB lseqB nxNZ mlastB masterCodec anr nul chg ckr hg fixed pool a program masterBytes mint tokenBytes deployment registry authority binding
    checkpointBytes destination profile release masterBump laneBump checkpointBump laneId tree laneRange
    (nz _ (by simp)) (nz _ (by simp)) outputOk programOk masterBytesOk checkpointBytesOk pdaL
  dsimp only [a] at masterSuccess checkpointSuccess laneSuccess
  dsimp only [a,WithdrawalValue60] at accountsOk
  simp [pair_forest.load_terminal_inputs_v1,Entry18,Slice.index_usize,Slice.len,core.slice.Slice.is_empty,
    splitOk,pair_forest.decode_terminal_request_box_v1,requestDecoded,
    masterSuccess,checkpointSuccess,laneSuccess,accountsOk,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier,
    outputOk,WithdrawalValue60,inputs,master,checkpoint,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms request_accounts124
#print axioms load_relative124
end AspisRefine.BorrowFix60
end
