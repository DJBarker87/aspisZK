# Full theorem statements

## AspisCheckpointImages121

```lean
theorem checkpoint_images121
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (root : Digest12) (cbump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1)
    (mi : Array U8 384#usize) (ci : Array U8 192#usize)
    (asset : id.asset_id = 1#u32)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan))
    (hm : encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi))
    (hc : encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci)) :
    encode_pool_v1_pair_forest_master_v1
      (MasterValue60 id.pool id.asset_mint id.token_program id.deployment_domain registry authority binding 1#u32 bump 1#u64 (laneSequences82 lanes)) = .ok (.Ok mi) ∧
    encode_pool_v1_pair_forest_checkpoint_v1
      (Stored59 root id.pool id.deployment_domain cbump 0#u64 (laneSequences82 lanes)) = .ok (.Ok ci)
```

## AspisCheckpointWithdrawClass121

```lean
theorem checkpoint_withdraw_class121 (lanes : Array LaneState59 8#usize) (lseqB : ∀ n ∈ (laneSequences82 lanes).val, n.val ≤ 1048576) (anr nul chg ckr rtr p0 : Digest12) (hg : ckr = anr) (anrC : CanonicalWords11 anr) (nulC : CanonicalWords11 nul) (chgC : CanonicalWords11 chg) (ckrC : CanonicalWords11 ckr) (rtrC : CanonicalWords11 rtr) (p0C : CanonicalWords11 p0)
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
    inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue60 (0#u64) anr nul chg (bytes 0) deployment (bytes 13))⟩ ∧
    inputs.master = MasterValue60 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump (1#u64) (laneSequences82 lanes) ∧
    inputs.checkpoint = CheckpointValue60 (0#u64) (laneSequences82 lanes) ckr (bytes 0) deployment checkpointBump ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 (MasterValue60 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump (1#u64) (laneSequences82 lanes) ) = .ok (.Ok m) ∧
    l = laneBytes3 (bytes 0) inputs.lane.lane_id laneBump tree ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree = tree ∧ inputs.lane.tree.next_leaf_index = 2#u64 ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok inputs.lane.lane_id) ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok c) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain60 (0#u64) ckr nul (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (AspisRefine.PoolHash4.RegistryDelay4 (bytes 0) authority binding rb delay)) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb)) ∧
    result.verified_afterstate.next_pair_index = 3#u64 ∧
    ClassTail60 nul p0 prev pool token loader system nativeLoader registryKey zero a bytes o registry binding inputs m c l ri ei result nextImage resultImage markerImage seed digest wire requestImage profile release rb eb hints hash base rent slot runtime lamports rest g r back background
```
