import AspisV2Complete37
import AspisWithdrawCoherentWitness25
import AspisWithdrawJointWitness25
import AspisWithdrawCarrierObs26

/-! Round 37, item 3 (witness). `withdraw_v2_witness35`: the one-tuple joint witness of the whole premise
conjunction of `withdraw_layer1_25` with the execution in the V2 branch of the verifier authentication, built over
`AccountsTwoLoader36` (account 9 under the upgradeable loader, account 15 under the legacy loader), the V2 master
(`master_codec_v2_36`), the V2 registry and entry images (`registryV2Image35`, `entryV2Image35`), the consistency
tables of `obs_consistent_v2_37` and `complete_observed_v2_37`. Row E (`thenRow`) is a named premise, used only to
apply `withdraw_layer1_25`.

Witness-chosen values (not hypotheses): the registry programdata address is the registry program bytes, the entry
programdata address is the verifier program bytes, both hash fields repeat these bytes, and the two programdata
keys are the registry key and the verifier key; the table theorem needs only that equal derivation inputs give equal
outputs, which these choices satisfy for every pair of stored bumps. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix37
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix35 AspisRefine.BorrowFix36
open AspisRefine.BorrowFix1 AspisRefine.Payment
open AspisRefine.BorrowFix25 (closed_groups25 Layer1Conclusion25 withdraw_layer1_25 EntryValueV2_25)
open AspisRefine.Carrier26
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def CompletedV2Whole37 (pool token : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (images : Fin 18 → Slice U8) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (base : account_write.AccountCopyV1) (bytes : Fin 19 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (entry : EntryValueV2_25) (entryImage : Array U8 320#usize)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14) (bump : U8) : Prop :=
  CompletedV2_37 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified entry entryImage g r bump ∧
  let plan := Plan21 token a bump
  let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
  let append := PageAppend12 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
  let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
  Layer1Conclusion25 pool token a wire slot rent runtime runtime root 1#usize

-- Composes the closed groups, the V2 prefix, the V2 tables and the V2 completion on seventeen-account tables;
-- no concrete hash, tree or recurrence reduction.
theorem relative_coherent_v2_37
    (pool token loader upgradeable system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo)
    (deployment registry binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb rpb eb epb : U8) (generation delay activation : U64)
    (slot : U64) (hdelay : delay ≠ 0#u64) (hslot : activation ≤ slot)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 18 → Slice U8) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14) (back : Fin 18 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) :
    ∃ (registryKey : solana_pubkey.Pubkey) (bytes : Fin 19 → Array U8 32#usize) (zero : solana_pubkey.Pubkey)
      (loaderBytes : Array U8 32#usize),
    let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
    solana_pubkey.Pubkey.new_from_array registry = .ok registryKey ∧
    solana_pubkey.Pubkey.to_bytes registryKey = .ok registry ∧
    solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero ∧
    solana_pubkey.Pubkey.to_bytes upgradeable = .ok loaderBytes ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
    ∀ (_ : ∀ b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9,loaderBytes],
      NonzeroBytes18 b) (_ : hints.next_page = 0#u8),
    ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (m : Array U8 384#usize)
      (c : Array U8 192#usize) (l : Array U8 768#usize) (inputs : pair_forest.TerminalInputsV1)
      (markerImage : Array U8 208#usize) (seed : Array U8 32#usize) (result : TerminalResult18)
      (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ ∧
    inputs.master = MasterValueV2_36 (bytes 0) (bytes 11) (bytes 15) deployment registry binding 1#u32 masterBump ∧
    inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok c) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2
      (Array.to_slice (registryV2Image35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay)) = .ok (.Ok (RegistryV2Value35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay)) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2
      (Array.to_slice (entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation)) = .ok (.Ok (EntryV2Value35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation)) ∧
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    let images := FullImagesV2_36 (registryV2Image35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay) (entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation) (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    ObsConsistentV2_37 pool token loader system nativeLoader zero registryKey upgradeable registryKey (a 9).key a bytes
      registry loaderBytes registry (bytes 9) images inputs hints profile release rb eb rpb epb digest seed hash rent g r back lamports
      dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) markerImage
      (RegistryV2Value35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay) (EntryV2Value35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation) ∧
    AllocationConsistent22 result nextImage resultImage ∧
    (pair_forest.require_delivery_carrier_v1 pool ((AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw) 17) ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ = .ok (.Ok ()) →
      AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      ObsV2_37 pool token loader system nativeLoader registryKey upgradeable a bytes inputs m c l (registryV2Image35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay) (entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation) images
        profile release registry binding loaderBytes registry (bytes 9) registry (bytes 9) rb rpb eb epb generation delay activation
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      CompletedV2_37 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
        (EntryV2Value35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation) (entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation) g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key)) := by
  obtain ⟨registryKey,registryCtor,registryReturned⟩ := fixed.2.1.2 registry
  let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
  obtain ⟨bytes,returned,_⟩ := select_key_table19 fixed.2.1 total (Key19 pool a)
  obtain ⟨zero,zeroCtor,_⟩ := fixed.2.1.2 ZeroKeyBytes20
  obtain ⟨loaderBytes,loaderBack⟩ := total upgradeable
  refine ⟨registryKey,bytes,zero,loaderBytes,registryCtor,registryReturned,zeroCtor,loaderBack,returned,?_⟩
  obtain ⟨closedLoad,closedMarker,closedValues,closedTag⟩ := closed_groups25
  intro nonzero nextZero
  obtain ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,requestEq,masterEq,checkpointEq,laneMaster,indexOne,
    laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,prepared⟩ :=
    relative_prefix37 (delivery := delivery) pool token loader upgradeable system nativeLoader registryKey raw bytes deployment registry binding profile release
      masterBump checkpointBump laneBump hints digest hash base rent runtime (lamports (a 4).lamports) g r
      fixed closedLoad closedMarker unique systemKey tokenKey returned
      (nz_subset37 (by simp [List.cons_subset]) nonzero) nextZero
  have nonzeroKeys : ∀ b ∈ [bytes 0,bytes 9,registry,binding,profile,release,loaderBytes,registry,bytes 9,registry,bytes 9], NonzeroBytes18 b :=
    nz_subset37 (by simp [List.cons_subset]) nonzero
  obtain ⟨result,next,nextImage,resultImage,nextIndex,against,nextOk,nextEncoded,resultEncoded,resultDecoded⟩ :=
    continuation_values_final22c (delivery := delivery) fixed candidateC closedValues (bytes 0) (bytes 1) (bytes 2) deployment (bytes 13)
      inputs.lane inputs.output_lane
      (nz_subset37 (by simp [List.cons_subset]) nonzero)
      laneMaster laneRange indexOne canonical nodes routed
  have tagImage := closedTag inputs.request (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery) requestImage
    (by rw [requestEq]) requestEncoded
  have tag : wire.val[5]? = some (2#u8) := by
    rw [wireBytes]
    simpa only [List.getElem?_append,requestImage.length_eq,UScalar.ofNatCore_val_eq,
      show (5:Nat) < 388 from by decide,ite_true] using tagImage
  have nzR : ∀ b ∈ [bytes 0,binding,registry,loaderBytes,registry,registry], NonzeroBytes18 b :=
    nz_subset37 (by simp [List.cons_subset]) nonzero
  have decodedR := registry_v2_decode35 fixed.2.2.2.2.1 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay nzR hdelay
  have nzE : ∀ b ∈ [bytes 0,bytes 9,profile,release,loaderBytes,bytes 9,bytes 9,binding], NonzeroBytes18 b :=
    nz_subset37 (by simp [List.cons_subset]) nonzero
  have decodedE := entry_v2_decode35 fixed.2.2.2.2.1 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation nzE
  let ri := registryV2Image35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay
  let ei := entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation
  let images := FullImagesV2_36 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
  let dispatch := Dispatch22 a requestImage
  let verified := VerifiedImage21 result nextImage resultImage
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,two_loader_key36] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,two_loader_data36] using handles
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have consistent := obs_consistent_v2_37 fixed pool token loader system nativeLoader zero registryKey upgradeable registryKey (a 9).key
    a bytes registry loaderBytes registry (bytes 9) images inputs hints profile release rb eb rpb epb digest seed hash rent g r back lamports
    dispatch verified
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) markerImage
    (RegistryV2Value35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay) (EntryV2Value35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation)
    uniqueA guards handlesA returned registryReturned loaderBack registryReturned (returned 9) (fun h => h)
    zeroCtor master mint checkpoint laneMaster
    (by simp [images,ri,ei,FullImagesV2_36,PrefixImages21]) nextIndex
  refine ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,decodedR,decodedE,nextIndex,
    consistent,allocation_consistent22 result nextImage resultImage,?_⟩
  intro carrier carried cloneRow obs
  have completed := complete_observed_v2_37 (delivery := delivery) pool token loader upgradeable system nativeLoader registryKey raw bytes
    deployment registry binding profile release loaderBytes registry (bytes 9) registry (bytes 9)
    masterBump checkpointBump rb rpb eb epb generation delay activation hints background wire requestImage m c l inputs markerImage
    digest seed hash base rent runtime lamports rest g r back result next nextImage resultImage slot fixed unique handles different
    verifierPool verifierToken tokenKey registryCtor registryReturned loaderBack returned nonzeroKeys hslot hdelay
    requestEq masterEq checkpointEq counter requestEncoded tag (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) against nextOk nextEncoded resultEncoded resultDecoded (prepared carrier)
    carried cloneRow obs
  exact ⟨completed,obs.1.1.1.2.2.2.2.1.2.2.2⟩


theorem withdraw_v2_witness35
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (pool token loader upgradeable system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo)
    (deployment registry binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb rpb eb epb : U8) (generation delay activation : U64)
    (slot : U64) (hdelay : delay ≠ 0#u64) (hslot : activation ≤ slot)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 18 → Slice U8) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14) (back : Fin 18 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data))
    (row : OptionTry26) (delivery : Array U8 32#usize) (H : solana_hash.Hash)
    (hashes : H = hash → delivery = digest) :
    ∃ (registryKey : solana_pubkey.Pubkey) (bytes : Fin 19 → Array U8 32#usize) (zero : solana_pubkey.Pubkey)
      (loaderBytes : Array U8 32#usize),
    let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
    solana_pubkey.Pubkey.new_from_array registry = .ok registryKey ∧
    solana_pubkey.Pubkey.to_bytes registryKey = .ok registry ∧
    solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero ∧
    solana_pubkey.Pubkey.to_bytes upgradeable = .ok loaderBytes ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
    ∀ (_ : ∀ b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9,loaderBytes],
      NonzeroBytes18 b) (_ : hints.next_page = 0#u8),
    ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (m : Array U8 384#usize)
      (c : Array U8 192#usize) (l : Array U8 768#usize) (inputs : pair_forest.TerminalInputsV1)
      (markerImage : Array U8 208#usize) (seed : Array U8 32#usize) (result : TerminalResult18)
      (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ ∧
    inputs.master = MasterValueV2_36 (bytes 0) (bytes 11) (bytes 15) deployment registry binding 1#u32 masterBump ∧
    inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok c) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v2
      (Array.to_slice (registryV2Image35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay)) = .ok (.Ok (RegistryV2Value35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay)) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2
      (Array.to_slice (entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation)) = .ok (.Ok (EntryV2Value35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation)) ∧
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    let images := FullImagesV2_36 (registryV2Image35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay) (entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation) (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    ObsConsistentV2_37 pool token loader system nativeLoader zero registryKey upgradeable registryKey (a 9).key a bytes
      registry loaderBytes registry (bytes 9) images inputs hints profile release rb eb rpb epb digest seed hash rent g r back lamports
      dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) markerImage
      (RegistryV2Value35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay) (EntryV2Value35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation) ∧
    AllocationConsistent22 result nextImage resultImage ∧
    CarrierConsistent26 a (bytes 0) images g r digest hash H delivery ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      ObsV2_37 pool token loader system nativeLoader registryKey upgradeable a bytes inputs m c l (registryV2Image35 (bytes 0) binding registry loaderBytes registry registry rb rpb generation delay) (entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation) images
        profile release registry binding loaderBytes registry (bytes 9) registry (bytes 9) rb rpb eb epb generation delay activation
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      ObsCarrier26 pool (a 17) (g 17) (r 17) (images 17) (bytes 18) wire.val H delivery →
      CompletedV2Whole37 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
        (EntryV2Value35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation) (entryV2Image35 (bytes 0) (bytes 9) profile release loaderBytes (bytes 9) (bytes 9) binding eb epb activation) g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key)) := by
  obtain ⟨registryKey,bytes,zero,loaderBytes,registryCtor,registryReturned,zeroCtor,loaderBack,returned,continuation⟩ :=
    relative_coherent_v2_37 (delivery := delivery) pool token loader upgradeable system nativeLoader raw deployment registry binding profile release
      masterBump checkpointBump laneBump rb rpb eb epb generation delay activation slot hdelay hslot hints background digest hash base rent runtime
      lamports rest g r back fixed total candidateC different verifierPool verifierToken unique systemKey tokenKey guards handles
  refine ⟨registryKey,bytes,zero,loaderBytes,registryCtor,registryReturned,zeroCtor,loaderBack,returned,?_⟩
  intro nonzero nextZero
  let a := AccountsTwoLoader36 pool token loader upgradeable system nativeLoader registryKey raw
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,two_loader_key36] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,two_loader_data36] using handles
  obtain ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,decodedR,decodedE,nextIndex,
    consistent,allocation,complete⟩ := continuation nonzero nextZero
  refine ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,decodedR,decodedE,nextIndex,
    consistent,allocation,carrier_consistent26 a (bytes 0) _ g r digest hash H delivery uniqueA guards handlesA hashes,?_⟩
  intro carried cloneRow obs obsCarrier
  have carrier := carrier_of_obs26 row fixed.1 pool (a 17)
    ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩
    (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery) rfl
    (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19]) (by simp [a,AccountsTwoLoader36,Accounts22,Accounts20,Accounts19])
    (g 17) (r 17) _ (bytes 18) wire.val H obsCarrier
  obtain ⟨completed,checkpointAddress⟩ := complete carrier carried cloneRow obs
  have concluded := withdraw_layer1_25 thenRow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ completed.2.2.1
  exact ⟨⟨completed,concluded⟩,checkpointAddress⟩

#print axioms relative_coherent_v2_37
#print axioms withdraw_v2_witness35
end AspisRefine.BorrowFix37
end
