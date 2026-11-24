import AspisWithdrawRelativePrefix22
import AspisWithdrawLoad124
import AspisWithdrawPage53
import AspisWithdrawLayout47
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix60
open AspisRefine.BorrowFix53
open AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix47 AspisRefine.BorrowFix52
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Round 56: `relative_prefix54w` with the digests separated and the destination owner field `o`; `relative_prefix22` (AspisWithdrawRelativePrefix22.lean) over a given lane tree of index 2 and the three-root page
`Page53 p0 (bytes 2) prev _`. Exposes every plain image precursor before Obs, retaining one request,
checkpoint, lane and stored-bump CREATE. Source stages then follow in order. -/
theorem relative_prefix124 (seq : U64) (lseq : Array U64 8#usize) (nx : U64) (mlast : Array U64 8#usize) (seqB : seq.val ≤ 1048576) (lseqB : ∀ n ∈ lseq.val, n.val ≤ 1048576) (nxNZ : nx ≠ 0#u64) (mlastB : ∀ n ∈ mlast.val, n.val ≤ 1048576) (masterCodec : MasterCodecGoal60) (anr nul chg ckr p0 : Digest12) (hg : ckr = anr) (anrC : CanonicalWords11 anr) (nulC : CanonicalWords11 nul) (chgC : CanonicalWords11 chg) (ckrC : CanonicalWords11 ckr) (p0C : CanonicalWords11 p0)
    (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest : Array U8 32#usize) (hash : solana_hash.Hash) (base : account_write.AccountCopyV1)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1) (balance : U64)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (prev : Digest12) (prevCanonical : CanonicalWords11 prev)
    (empty : EmptyRoots12) (tree : Tree12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) (indexTwo : tree.next_leaf_index = 2#u64)
    (treeRoot : CanonicalWords11 tree.root) (treeNodes : CanonicalNodes12 tree.frontier)
    (treeShape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (o : Array U8 32#usize) (ownerKey : solana_pubkey.Pubkey)
    (ownerCtor : solana_pubkey.Pubkey.new_from_array o = .ok ownerKey)
    (fixed : Fixed10) (closedLoad : ClosedLoad19) (closedMarker : ClosedMarker21)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (Accounts22 pool token loader system nativeLoader registryKey raw) i) = .ok (bytes i))
    (nonzero : ∀ b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release],
      NonzeroBytes18 b) (nextZero : hints.next_page = 0#u8) :
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (masterImage : Array U8 384#usize)
      (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize),
    inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue60 seq anr nul chg (bytes 0) deployment (bytes 13))⟩ ∧
    inputs.master = MasterValue60 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump nx mlast ∧
    inputs.checkpoint = CheckpointValue60 seq lseq ckr (bytes 0) deployment checkpointBump ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 (MasterValue60 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump nx mlast ) = .ok (.Ok masterImage) ∧
    laneImage = laneBytes3 (bytes 0) inputs.lane.lane_id laneBump tree ∧
    inputs.lane.bump = laneBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree = tree ∧ inputs.lane.tree.next_leaf_index = 2#u64 ∧
    inputs.lane.lane_id = inputs.output_lane ∧ inputs.lane.lane_id.val < 8 ∧
    CanonicalWords11 inputs.lane.tree.root ∧ CanonicalNodes12 inputs.lane.tree.frontier ∧
    (∃ headBytes : Array U8 88#usize, ∃ tailBytes : Array U8 672#usize, Array.to_slice laneImage = LaneCounter52 headBytes tailBytes) ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok inputs.output_lane) ∧
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request = .ok (.Ok requestImage) ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain60 seq ckr nul (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    (ObsPrepare60 nul pool token loader system nativeLoader a bytes o inputs masterImage checkpointImage laneImage
      (Page53 p0 (bytes 2) prev inputs.lane) hints digest seed hash base rent balance g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧ inputs.hints = hints ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
        .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,3#u16⟩,
          ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (Plan21 token a hints.vault_authority),none),runtime)) := by
  dsimp only
  let raw' := Raw22 registryKey raw
  let a := Accounts20 pool token loader system nativeLoader raw'
  have uniqueRaw : Function.Injective (fun i => (raw' i).key) := by simpa only [raw',raw_key22] using unique
  have systemRaw : (raw' 6).key = system := by simpa only [raw',raw_key22] using systemKey
  have tokenRaw : (raw' 15).key = token := by simpa only [raw',raw_key22] using tokenKey
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,masterEnc,laneEq,laneBumpEq,
    laneMaster,laneTree,indexTwo,laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,wireBytes,checkpointEncoded,load⟩ :=
    load_relative124 seq lseq nx mlast seqB lseqB nxNZ mlastB masterCodec anr nul chg ckr hg anrC nulC chgC ckrC pool token loader system raw' (bytes 17) (bytes 0) (bytes 11) (bytes 15)
      deployment registry authority binding (bytes 1) (bytes 13) profile release masterBump checkpointBump laneBump hints empty tree emptyOk indexTwo treeRoot treeNodes treeShape fixed closedLoad nonzero
  have nz : ∀ b ∈ [bytes 0,deployment,profile,release], NonzeroBytes18 b := by
    intro b hb; apply nonzero b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto
  obtain ⟨markerImage,encoded⟩ := closedMarker.1 _ (marker_valid60 seq seqB ckr nul ckrC nulC (bytes 0) deployment profile release nz)
  obtain ⟨seed,packed,ascii⟩ := closedMarker.2 digest
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,markerImage,seed,
    requestEq,masterEq,checkpointEq,masterEnc,laneEq,laneBumpEq,laneMaster,laneTree,indexTwo,laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,
    wireBytes,checkpointEncoded,encoded,packed,ascii,?_⟩
  intro obs
  obtain ⟨layoutObs,markerObs,tokenObs,systemId,nativeId,lamports,exempt⟩ := obs
  have oldObs : ObsLoad19 pool (Accounts19 pool token loader system raw') (bytes 17) (bytes 1)
      inputs masterImage checkpointImage laneImage g r := by
    simpa [ObsLoad19,ObsCheckpoint19,a,Accounts22,Accounts20,raw'] using layoutObs.1
  have loaded : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) := by
    rw [corrected_load20]; exact load g r oldObs
  have fields := load_fields20 pool a wire (Array.to_slice requestImage) hints inputs
    (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) loaded
  have withdrawal : inputs.withdrawal = true := by simpa only [requestEq] using fields.2
  have page := page_boundary53 p0 p0C fixed pool a inputs.lane prev (bytes 2) hints.current_page (g 3) (r 3)
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19]) indexTwo prevCanonical canonical layoutObs.2.1
  have page' : pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true (some inputs.hints.current_page) =
      .ok (.Ok ⟨(a 2).key,0#u64,0#u64,3#u16⟩) := by rw [fields.1]; exact page
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,corrected_key20] using uniqueRaw
  have layout := layout_from_page47 fixed pool a inputs.lane inputs.hints _ uniqueA indexTwo
    (by rw [fields.1]; exact nextZero) layoutObs.2.2 page'
  have layout' : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.hints =
      .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,3#u16⟩)) := by simpa only [withdrawal] using layout
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have address := marker_address21 fixed pool (a 0).key (a 4).key (bytes 0) digest seed nul hash
    (Array.to_slice seed) nulC masterBytes packed markerObs.1
  have markerPlain := marker_plan21 fixed pool a _ markerImage seed (g 4) (r 4)
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by intro eq; have bad := congrArg Fin.val (uniqueA eq); norm_num at bad) masterBytes encoded address markerObs.2.1 markerObs.2.2
  have markerValue : MarkerValue20 (bytes 0) inputs (WithdrawalValue60 seq anr nul chg (bytes 0) deployment (bytes 13)) =
      MarkerPlain60 seq ckr nul (bytes 0) deployment profile release := by
    simp [MarkerValue20,MarkerPlain60,masterEq,checkpointEq,requestEq,CheckpointValue60,WithdrawalValue60,MasterValue60]
  have markerOk : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 (bytes 0) inputs (WithdrawalValue60 seq anr nul chg (bytes 0) deployment (bytes 13))) =
      .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩) := by rw [markerValue]; exact markerPlain
  have planned := token_plan60 seq nx mlast fixed pool token loader system nativeLoader raw' bytes o ownerKey ownerCtor anr nul chg deployment registry authority binding profile release
    masterBump hints base g r uniqueRaw tokenRaw returned tokenObs
  have planned' : pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints = .ok (.Ok (some (Plan21 token a hints.vault_authority))) := by
    rw [fields.1,masterEq,requestEq]; exact planned
  have payer := payer_corrected20 fixed pool token loader system nativeLoader raw' systemRaw systemId nativeId
  have prepared := prepare_from_plan21 fixed pool a inputs _ _ markerImage seed _ rent runtime (bytes 0)
    (by rw [requestEq]) masterBytes layout' payer markerOk planned' (g 4) (r 4) balance
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    markerObs.2.1 markerObs.2.2 lamports exempt
  exact ⟨loaded,fields.1,prepared⟩

#print axioms relative_prefix124
end AspisRefine.BorrowFix60
end
