import AspisWithdrawCoherentWitness25
import AspisWithdrawComplete60
import AspisWithdrawRelativePrefix124
import AspisWithdrawValues60
import AspisWithdrawObsConsistent53
import AspisWithdrawComplete52

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix60
open AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix25 AspisRefine.PoolHash52 AspisRefine.BorrowFix52
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment

/- Round 56: `relative_coherent54w` with separate digests and the owner field `o`. Corrected complete relative withdrawal witness. The refuted canonical-only
encoder target is replaced with its explicitly shaped positive-index target. All keys and plain source outputs
are selected before Obs. Consistency is proved before Obs is assumed. -/
-- This declaration composes the twelve proved targets, the registry domain theorem and seventeen-account tables, with the conjuncts passed through from the prefix (round 54) and the destination
-- owner field `o`; limit 800000 for this declaration only (default 200000 ends in a whnf timeout, compiled in round 60); the round-22 form needed 400000. The digests are separate parameters; no concrete hash, tree or recurrence is reduced.
set_option maxHeartbeats 800000 in
-- Resolve the normalized AccountInfo aliases transparently during composition.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem relative_coherent124 (seq : U64) (lseq : Array U64 8#usize) (nx : U64) (mlast : Array U64 8#usize) (seqB : seq.val ≤ 1048576) (lseqB : ∀ n ∈ lseq.val, n.val ≤ 1048576) (nxNZ : nx ≠ 0#u64) (mlastB : ∀ n ∈ mlast.val, n.val ≤ 1048576) (masterCodec : MasterCodecGoal60) (anr nul chg ckr rtr p0 : Digest12) (hg : ckr = anr) (anrC : CanonicalWords11 anr) (nulC : CanonicalWords11 nul) (chgC : CanonicalWords11 chg) (ckrC : CanonicalWords11 ckr) (rtrC : CanonicalWords11 rtr) (p0C : CanonicalWords11 p0)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (prev : Digest12) (prevCanonical : CanonicalWords11 prev)
    (empty : EmptyRoots12) (tree : Tree12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) (indexTwo : tree.next_leaf_index = 2#u64)
    (treeRoot : CanonicalWords11 tree.root) (treeNodes : CanonicalNodes12 tree.frontier)
    (treeShape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (masterBump checkpointBump laneBump rb eb : U8) (delay : U64) (hdelay : delay ≠ 0#u64) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (slot : U64)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (o : Array U8 32#usize) (ownerKey : solana_pubkey.Pubkey)
    (ownerCtor : solana_pubkey.Pubkey.new_from_array o = .ok ownerKey)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) :
    ∃ (registryKey : solana_pubkey.Pubkey) (bytes : Fin 18 → Array U8 32#usize) (zero : solana_pubkey.Pubkey),
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    solana_pubkey.Pubkey.new_from_array registry = .ok registryKey ∧
    solana_pubkey.Pubkey.to_bytes registryKey = .ok registry ∧
    solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
    ∀ (_ : ∀ b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9],
      NonzeroBytes18 b) (_ : hints.next_page = 0#u8),
    ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (m : Array U8 384#usize)
      (c : Array U8 192#usize) (l : Array U8 768#usize) (inputs : pair_forest.TerminalInputsV1)
      (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
      (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18)
      (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue60 seq anr nul chg (bytes 0) deployment (bytes 13))⟩ ∧
    inputs.master = MasterValue60 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump nx mlast ∧
    inputs.checkpoint = CheckpointValue60 seq lseq ckr (bytes 0) deployment checkpointBump ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 (MasterValue60 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump nx mlast ) = .ok (.Ok m) ∧
    l = laneBytes3 (bytes 0) inputs.lane.lane_id laneBump tree ∧
    inputs.lane.bump = laneBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree = tree ∧ inputs.lane.tree.next_leaf_index = 2#u64 ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok inputs.lane.lane_id) ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok c) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain60 seq ckr nul (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (AspisRefine.PoolHash4.RegistryDelay4 (bytes 0) authority binding rb delay)) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb)) ∧
    result.verified_afterstate.next_pair_index = 3#u64 ∧
    let images := FullImages22 ri ei (PrefixImages60 background m c l (Page53 p0 (bytes 2) prev inputs.lane) token base bytes o)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    ObsConsistent53 nul pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints profile release rb eb
      digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) o) 1#u8) markerImage ∧
    AllocationConsistent22 result nextImage resultImage ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      Obs60 nul p0 prev pool token loader system nativeLoader registryKey a bytes o inputs m c l ri ei images profile release rb eb
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      Completed60 pool token a wire slot rent runtime images lamports rest base bytes o inputs markerImage seed dispatch verified
        (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key)) := by
  obtain ⟨registryKey,registryCtor,registryReturned⟩ := fixed.2.1.2 registry
  let a := Accounts22 pool token loader system nativeLoader registryKey raw
  obtain ⟨bytes,returned,_⟩ := select_key_table19 fixed.2.1 total (Key19 pool a)
  obtain ⟨zero,zeroCtor,_⟩ := fixed.2.1.2 ZeroKeyBytes20
  refine ⟨registryKey,bytes,zero,registryCtor,registryReturned,zeroCtor,returned,?_⟩
  obtain ⟨closedLoad,closedMarker,closedValues,closedTag⟩ := closed_groups25
  intro nonzero nextZero
  have nz (b) (hb : b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9]) := nonzero b hb
  obtain ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,requestEq,masterEq,checkpointEq,masterEnc,laneEq,laneBumpEq,laneMaster,laneTree,indexTwo,
    laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,prepared⟩ :=
    relative_prefix124 seq lseq nx mlast seqB lseqB nxNZ mlastB masterCodec anr nul chg ckr p0 hg anrC nulC chgC ckrC p0C pool token loader system nativeLoader registryKey raw bytes deployment registry authority binding profile release
      masterBump checkpointBump laneBump hints digest hash base rent runtime (lamports (a 4).lamports) g r
      prev prevCanonical empty tree emptyOk indexTwo treeRoot treeNodes treeShape
      o ownerKey ownerCtor fixed closedLoad closedMarker unique systemKey tokenKey returned
      (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto) nextZero
  obtain ⟨ri,ei,decodedR,decodedE⟩ := (AspisRefine.PoolHash4.registry_images_largest_domain4 fixed.2.2.2.2.1 (bytes 0) (bytes 9)
    authority binding profile release rb eb delay
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto)).mpr hdelay
  obtain ⟨result,next,nextImage,resultImage,nextIndex,against,nextOk,nextEncoded,resultEncoded,resultDecoded⟩ :=
    continuation_values60 seq lseq nx mlast seqB lseqB nxNZ mlastB masterCodec anr nul chg ckr rtr hg anrC nulC chgC ckrC rtrC fixed candidateC (bytes 0) (bytes 1) (bytes 2) deployment (bytes 13)
      inputs.lane inputs.output_lane
      (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto)
      laneMaster laneRange indexTwo canonical nodes routed
  have tagImage := closedTag inputs.request (WithdrawalValue60 seq anr nul chg (bytes 0) deployment (bytes 13)) requestImage
    (by rw [requestEq]) requestEncoded
  have tag : wire.val[5]? = some (2#u8) := by
    rw [wireBytes]
    simpa only [List.getElem?_append,requestImage.length_eq,UScalar.ofNatCore_val_eq,
      show (5:Nat) < 320 from by decide,ite_true] using tagImage
  let images := FullImages22 ri ei (PrefixImages60 background m c l (Page53 p0 (bytes 2) prev inputs.lane) token base bytes o)
  let dispatch := Dispatch22 a requestImage
  let verified := VerifiedImage21 result nextImage resultImage
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,Accounts22,corrected_key20,raw_key22] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,Accounts22,corrected_data20,raw_data22] using handles
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have consistent := obs_consistent53 nul fixed pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints
    profile release rb eb digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) o) 1#u8) markerImage
    uniqueA guards handlesA returned registryReturned zeroCtor master mint checkpoint laneMaster
    (by simp [images,FullImages22,PrefixImages60,PrefixImages21]) nextIndex
  have laneRoute : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok inputs.lane.lane_id) := by
    rw [laneOutput]; exact routed
  refine ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,ri,ei,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,masterEnc,laneEq,laneBumpEq,laneMaster,laneTree,indexTwo,laneRoute,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,decodedR,decodedE,nextIndex,
    consistent,allocation_consistent22 result nextImage resultImage,?_⟩
  intro carried cloneRow obs
  have completed := complete_observed60 seq lseq nx mlast seqB lseqB nxNZ mlastB masterCodec anr nul chg ckr rtr p0 hg anrC nulC chgC ckrC rtrC p0C pool token loader system nativeLoader registryKey raw bytes o ownerKey ownerCtor deployment registry authority binding profile release
    prev masterBump checkpointBump rb eb delay hints background wire requestImage m c l inputs markerImage digest seed hash base rent runtime lamports rest
    g r back ri ei result next nextImage resultImage slot fixed unique handles different verifierPool verifierToken tokenKey registryCtor returned
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto)
    requestEq masterEq checkpointEq counter requestEncoded tag decodedR decodedE against nextOk nextEncoded resultEncoded resultDecoded prepared
    carried cloneRow obs
  exact ⟨completed,obs.1.1.1.2.2.2.2.1.2.2.2⟩

#print axioms relative_coherent124
end AspisRefine.BorrowFix60
end
