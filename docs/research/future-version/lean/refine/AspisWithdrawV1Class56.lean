import AspisWithdrawClass53
import AspisTxWithdrawV1_42
import AspisWithdrawJointWitness56

/-! Round 56, part 1h. The withdrawal (V1 registry branch) at a lane tree of index 2, with the anchor root `anr`, nullifier digest `nul`, change commitment `chg`, checkpoint root `ckr` (`hg : ckr = anr`),
result root `rtr`, first retained root `p0` and the destination token account's owner field `o` as separate parameters, is in the class `kind` of `TxClass51`. It is `tx_class54_withdrawalV1`
(AspisWithdrawV1Class54.lean) over `relative_whole_and_consistent56`, with `withdraw_class53` (AspisWithdrawClass53.lean, generic in the two token-image heads) unchanged. The lane the withdrawal reads is
the lane of `nul`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix56
open AspisRefine.BorrowFix53
open AspisRefine.BorrowFix24 AspisRefine.BorrowFix22 AspisRefine.BorrowFix46 AspisRefine.PoolHash52 AspisRefine.BorrowFix52 AspisRefine.BorrowFix51
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix25
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.Pool.VaultCons.Trace6
attribute [local instance] Classical.propDecidable

theorem tx_class56_withdrawalV1 (anr nul chg ckr rtr p0 : Digest12) (hg : ckr = anr) (anrC : CanonicalWords11 anr) (nulC : CanonicalWords11 nul) (chgC : CanonicalWords11 chg) (ckrC : CanonicalWords11 ckr) (rtrC : CanonicalWords11 rtr) (p0C : CanonicalWords11 p0)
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
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data))
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct) :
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
    inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue56 anr nul chg (bytes 0) deployment (bytes 13))⟩ ∧
    inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
    inputs.checkpoint = CheckpointValue56 ckr (bytes 0) deployment checkpointBump ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 (MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump) = .ok (.Ok m) ∧
    l = laneBytes3 (bytes 0) inputs.lane.lane_id laneBump tree ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree = tree ∧ inputs.lane.tree.next_leaf_index = 2#u64 ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok inputs.lane.lane_id) ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok c) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain56 ckr nul (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (AspisRefine.PoolHash4.RegistryDelay4 (bytes 0) authority binding rb delay)) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb)) ∧
    result.verified_afterstate.next_pair_index = 3#u64 ∧
    let images := FullImages22 ri ei (PrefixImages56 background m c l (Page53 p0 (bytes 2) prev inputs.lane) token base bytes o)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    let plan := Plan21 token a hints.vault_authority
    let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
    let append := PageAppend52 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
    let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) o) 1#u8)
    ObsConsistent53 nul pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints profile release rb eb
      digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) o) 1#u8) markerImage ∧
    AllocationConsistent22 result nextImage resultImage ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      Obs56 nul p0 prev pool token loader system nativeLoader registryKey a bytes o inputs m c l ri ei images profile release rb eb
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      CompletedFull56 pool token a wire slot rent runtime images lamports rest base bytes o inputs markerImage seed dispatch verified
        (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key) ∧
      ∀ (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)),
      (∀ nk d, nonce = some (nk, d) → (root.pre nk).copied_owner = system) →
      ∀ (initial : account_write.AccountCopyV1),
      TxClass51 pool token (a 12).key initial (TxOf42 root (Preimage42 root.pre fp prior nonce))
        (Rss42 token root)) := by
  have w := relative_whole_and_consistent56 anr nul chg ckr rtr p0 hg anrC nulC chgC ckrC rtrC p0C pool token loader system nativeLoader raw
    deployment registry authority binding profile release prev prevCanonical empty tree emptyOk indexTwo treeRoot treeNodes treeShape masterBump checkpointBump laneBump rb eb delay hdelay
    hints background digest hash base rent runtime lamports rest slot g r back o ownerKey ownerCtor fixed total candidateC thenRow
    different verifierPool verifierToken unique systemKey tokenKey guards handles
  dsimp only at w ⊢
  obtain ⟨registryKey, bytes, zero, registryCtor, registryReturned, zeroCtor, returned, continuation⟩ := w
  refine ⟨registryKey, bytes, zero, registryCtor, registryReturned, zeroCtor, returned, ?_⟩
  intro nonzero nextZero
  obtain ⟨wire, requestImage, m, c, l, inputs, markerImage, seed, ri, ei, result, nextImage, resultImage,
    requestEq, masterEq, checkpointEq,masterEnc,laneEq, laneMaster, laneTree, indexTwo, laneRoute, wireBytes, checkpointEncoded, markerEncoded,
    packed, ascii, decodedR, decodedE, nextIndex, consistent, allocation, complete⟩ := continuation nonzero nextZero
  refine ⟨wire, requestImage, m, c, l, inputs, markerImage, seed, ri, ei, result, nextImage, resultImage,
    requestEq, masterEq, checkpointEq,masterEnc,laneEq, laneMaster, laneTree, indexTwo, laneRoute, wireBytes, checkpointEncoded, markerEncoded,
    packed, ascii, decodedR, decodedE, nextIndex, consistent, allocation, ?_⟩
  intro carried cloneRow obs
  obtain ⟨⟨completed, concluded⟩, checkpointAddress⟩ := complete carried cloneRow obs
  refine ⟨⟨completed, concluded⟩, checkpointAddress, ?_⟩
  intro fp prior nonce nonceSystem initial
  rcases id completed with ⟨sites, writes, ant, vc, -⟩
  let a := Accounts22 pool token loader system nativeLoader registryKey raw
  let images := FullImages22 ri ei (PrefixImages56 background m c l (Page53 p0 (bytes 2) prev inputs.lane) token base bytes o)
  have uniqueA : Function.Injective (fun i => (a i).key) := by
    simpa only [a, Accounts22, corrected_key20, raw_key22] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by
    simpa only [a, Accounts22, corrected_data20, raw_data22] using handles
  have own12 : (a 12).owner = token := by
    simp [a, Accounts22, Accounts20, Accounts19, Raw22]
  have own13 : (a 13).owner = token := by
    simp [a, Accounts22, Accounts20, Accounts19, Raw22]
  have c12 : Cells18 a images (a 12).data =
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 1#u8).copied_data.deref := by
    rw [cells_at18 a images handlesA 12]
    simp [images, FullImages22, PrefixImages56, PrefixImages21]
  have c13 : Cells18 a images (a 13).data =
      (TokenImage10 base token (Head14 (bytes 11) o) 0#u8).copied_data.deref := by
    rw [cells_at18 a images handlesA 13]
    simp [images, FullImages22, PrefixImages56, PrefixImages21]
  exact withdraw_class53 2 thenRow pool token system a wire slot rent runtime (Cells18 a images) lamports rest _ _ _ _ _
    base (Head14 (bytes 11) (bytes 14)) (Head14 (bytes 11) o) ant vc.1 rfl rfl uniqueA own12 own13 c12 c13
    systemId systemTokenRow fp prior nonce nonceSystem initial

#print axioms tx_class56_withdrawalV1
end AspisRefine.BorrowFix56
end
