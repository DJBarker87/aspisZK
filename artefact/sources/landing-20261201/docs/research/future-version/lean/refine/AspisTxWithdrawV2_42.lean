import AspisTxWithdraw42
import AspisV2Witness37
import AspisWithdrawCarrierObs26

/-! Round 42, kind 5, V2 registry branch. Hypotheses: those of `withdraw_v2_witness35`, unchanged, plus the System
program identity `systemId` and the adopted row `poolSystemTokenDistinct`; `thenRow` is row E and enters
`Tx41.withdrawal` as `rowE`. The added conjunct is built under the same carried/clone/observation
hypotheses, from the `WithdrawAntecedent18` and verifier conclusion that the witness already proves. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix42
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix35 AspisRefine.BorrowFix36
open AspisRefine.BorrowFix37 AspisRefine.BorrowFix1 AspisRefine.Payment
open AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix16
open AspisRefine.BorrowFix25 (closed_groups25 Layer1Conclusion25 withdraw_layer1_25 EntryValueV2_25)
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41
open AspisRefine.Carrier26
attribute [local instance] Classical.propDecidable

theorem tx_witness42_withdrawalV2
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
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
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
    let plan := Plan21 token a hints.vault_authority
    let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
    let append := PageAppend12 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
    let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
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
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key) ∧
      ∀ (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)),
      (∀ nk d, nonce = some (nk, d) → (root.pre nk).copied_owner = system) →
      ∃ x : Tx41 pool token (TxOf42 root (Preimage42 root.pre fp prior nonce)) (Rss42 token root),
        x.kind42 = 5 ∧ x.vault = (a 12).key ∧
        PhysicalTransaction pool token (a 12).key (TxOf42 root (Preimage42 root.pre fp prior nonce))
          (Rss42 token root) ∧
        SolvencyConclusion4 pool token (a 12).key [Rss42 token root]
          (TxOf42 root (Preimage42 root.pre fp prior nonce)).1.before
          (TxOf42 root (Preimage42 root.pre fp prior nonce)).1.after)   := by
  have w := AspisRefine.BorrowFix37.withdraw_v2_witness35 thenRow pool token loader upgradeable system nativeLoader raw
    deployment registry binding profile release masterBump checkpointBump laneBump rb rpb eb epb generation delay
    activation slot hdelay hslot hints background digest hash base rent runtime lamports rest g r back fixed total
    candidateC different verifierPool verifierToken unique systemKey tokenKey guards handles row delivery H hashes
  dsimp only at w ⊢
  obtain ⟨registryKey, bytes, zero, loaderBytes, registryCtor, registryReturned, zeroCtor, loaderBack, returned,
    continuation⟩ := w
  refine ⟨registryKey, bytes, zero, loaderBytes, registryCtor, registryReturned, zeroCtor, loaderBack, returned, ?_⟩
  intro nonzero nextZero
  obtain ⟨wire, requestImage, m, c, l, inputs, markerImage, seed, result, nextImage, resultImage,
    requestEq, masterEq, checkpointEq, laneMaster, indexOne, wireBytes, checkpointEncoded, markerEncoded,
    packed, ascii, decodedR, decodedE, nextIndex, consistent, allocation, carrierTables, complete⟩ := continuation nonzero nextZero
  refine ⟨wire, requestImage, m, c, l, inputs, markerImage, seed, result, nextImage, resultImage,
    requestEq, masterEq, checkpointEq, laneMaster, indexOne, wireBytes, checkpointEncoded, markerEncoded,
    packed, ascii, decodedR, decodedE, nextIndex, consistent, allocation, carrierTables, ?_⟩
  intro carried cloneRow obs obsCarrier
  obtain ⟨⟨completed, concluded⟩, checkpointAddress⟩ := complete carried cloneRow obs obsCarrier
  refine ⟨⟨completed, concluded⟩, checkpointAddress, ?_⟩
  intro fp prior nonce nonceSystem
  rcases id completed with ⟨sites, writes, ant, vc, -⟩
  exact withdraw_inhabitant42 thenRow pool token system _ wire slot rent runtime _ lamports rest _ _ _ _ _ _ _ ant
    vc.1 rfl systemId systemTokenRow fp prior nonce nonceSystem

#print axioms tx_witness42_withdrawalV2
end AspisRefine.BorrowFix42
end
