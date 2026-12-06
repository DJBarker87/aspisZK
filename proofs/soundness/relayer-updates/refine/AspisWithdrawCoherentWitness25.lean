import AspisWithdrawComplete25
import AspisWithdrawCoherentWitness22
import AspisPoolHashWithdrawBundle4
import AspisPoolHashRegistryCorrected4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix25
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment

/-- The four closed groups other than the registry image, assembled from the twelve proved POOL-HASH targets. -/
theorem closed_groups25 :
    ClosedLoad19 ∧ ClosedMarker21 ∧ ClosedValues22c ∧ WithdrawalWireTagGoal22 := by
  obtain ⟨request,hint,checkpoint,frontier,markerEnc,markerPack,validation,nextLane,authLane,resultEnc,terminalCodec,wireTag⟩ :=
    AspisRefine.PoolHash4.proved_targets_withdraw4
  exact ⟨⟨request,hint,checkpoint,frontier⟩,⟨markerEnc,markerPack⟩,⟨validation,nextLane,authLane,resultEnc,terminalCodec⟩,wireTag⟩

/- Corrected complete relative withdrawal witness. The refuted canonical-only
encoder target is replaced with its explicitly shaped positive-index target. All keys and plain source outputs
are selected before Obs. Consistency is proved before Obs is assumed. -/
-- This declaration composes the twelve proved targets, the registry domain theorem and seventeen-account
-- tables, with two added decode conjuncts; the round-22 form needed 400000. No concrete hash, tree or recurrence reduction.
set_option maxHeartbeats 800000 in
-- Resolve the normalized AccountInfo aliases transparently during composition.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem relative_coherent25
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb eb : U8) (delay : U64) (hdelay : delay ≠ 0#u64) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 18 → Slice U8) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (slot : U64)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14) (back : Fin 18 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) :
    ∃ (registryKey : solana_pubkey.Pubkey) (bytes : Fin 19 → Array U8 32#usize) (zero : solana_pubkey.Pubkey),
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    solana_pubkey.Pubkey.new_from_array registry = .ok registryKey ∧
    solana_pubkey.Pubkey.to_bytes registryKey = .ok registry ∧
    solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
    ∀ (_ : ∀ b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9],
      NonzeroBytes18 b) (_ : hints.next_page = 0#u8),
    ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (m : Array U8 384#usize)
      (c : Array U8 192#usize) (l : Array U8 768#usize) (inputs : pair_forest.TerminalInputsV1)
      (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
      (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18)
      (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ ∧
    inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
    inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok c) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (AspisRefine.PoolHash4.RegistryDelay4 (bytes 0) authority binding rb delay)) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb)) ∧
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    let images := FullImages22 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    ObsConsistent21 pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints profile release rb eb
      digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) markerImage ∧
    AllocationConsistent22 result nextImage resultImage ∧
    (pair_forest.require_delivery_carrier_v1 pool (Accounts22 pool token loader system nativeLoader registryKey raw 17) ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ = .ok (.Ok ()) →
      AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      Obs22 pool token loader system nativeLoader registryKey a bytes inputs m c l ri ei images profile release rb eb
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      Completed22 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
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
  have nz (b) (hb : b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9]) := nonzero b hb
  obtain ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,requestEq,masterEq,checkpointEq,laneMaster,indexOne,
    laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,prepared⟩ :=
    relative_prefix22 (delivery := delivery) pool token loader system nativeLoader registryKey raw bytes deployment registry authority binding profile release
      masterBump checkpointBump laneBump hints digest hash base rent runtime (lamports (a 4).lamports) g r
      fixed closedLoad closedMarker unique systemKey tokenKey returned
      (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto) nextZero
  obtain ⟨ri,ei,decodedR,decodedE⟩ := (AspisRefine.PoolHash4.registry_images_largest_domain4 fixed.2.2.2.2.1 (bytes 0) (bytes 9)
    authority binding profile release rb eb delay
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto)).mpr hdelay
  obtain ⟨result,next,nextImage,resultImage,nextIndex,against,nextOk,nextEncoded,resultEncoded,resultDecoded⟩ :=
    continuation_values_final22c (delivery := delivery) fixed candidateC closedValues (bytes 0) (bytes 1) (bytes 2) deployment (bytes 13)
      inputs.lane inputs.output_lane
      (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto)
      laneMaster laneRange indexOne canonical nodes routed
  have tagImage := closedTag inputs.request (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery) requestImage
    (by rw [requestEq]) requestEncoded
  have tag : wire.val[5]? = some (2#u8) := by
    rw [wireBytes]
    simpa only [List.getElem?_append,requestImage.length_eq,UScalar.ofNatCore_val_eq,
      show (5:Nat) < 388 from by decide,ite_true] using tagImage
  let images := FullImages22 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
  let dispatch := Dispatch22 a requestImage
  let verified := VerifiedImage21 result nextImage resultImage
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,Accounts22,corrected_key20,raw_key22] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,Accounts22,corrected_data20,raw_data22] using handles
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have consistent := obs_consistent21 fixed pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints
    profile release rb eb digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) markerImage
    uniqueA guards handlesA returned registryReturned zeroCtor master mint checkpoint laneMaster
    (by simp [images,FullImages22,PrefixImages21]) nextIndex
  refine ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,ri,ei,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,decodedR,decodedE,nextIndex,
    consistent,allocation_consistent22 result nextImage resultImage,?_⟩
  intro carrier carried cloneRow obs
  have completed := complete_observed25 (delivery := delivery) pool token loader system nativeLoader registryKey raw bytes deployment registry authority binding profile release
    masterBump checkpointBump rb eb delay hints background wire requestImage m c l inputs markerImage digest seed hash base rent runtime lamports rest
    g r back ri ei result next nextImage resultImage slot fixed unique handles different verifierPool verifierToken tokenKey registryCtor returned
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢
        rcases hb with rfl | rfl | rfl <;> simp)
    requestEq masterEq checkpointEq counter requestEncoded tag (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) decodedR decodedE against nextOk nextEncoded resultEncoded resultDecoded (prepared carrier)
    carried cloneRow obs
  exact ⟨completed,obs.1.1.1.2.2.2.2.1.2.2.2⟩

#print axioms closed_groups25
#print axioms relative_coherent25
end AspisRefine.BorrowFix25
end
