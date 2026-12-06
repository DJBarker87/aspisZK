# Round 25 statements

Statements are copied from the committed sources; proofs are in the named files. Module SHA256 values are those of the exact-source receipts in COMPILES.json and FINAL.json.

## `registry_auth25`

`lean/refine/AspisWithdrawRegistryAuth25.lean:16`, module sha256 `794fcfabafdc68ddfa689d659f664a79995c0540b25ee3e8f69db0a6f42c2ca5`. Registry authentication with a delay parameter (round 21 theorem generalised in one field).

```lean
theorem registry_auth25 (fixed : Fixed10)
    (a : Fin 17 → solana_account_info.AccountInfo) (registryKey : solana_pubkey.Pubkey)
    (master verifier registryBytes authority binding profile release : Array U8 32#usize)
    (rb eb : U8) (delay : U64) (ri : Array U8 128#usize) (ei : Array U8 192#usize)
    (slot : U64) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (nonzero : ∀ b ∈ [registryBytes,authority,binding], NonzeroBytes18 b)
    (readonly : (a 7).owner = registryKey ∧ (a 8).owner = registryKey ∧
      (a 7).is_signer = false ∧ (a 8).is_signer = false ∧
      (a 7).is_writable = false ∧ (a 8).is_writable = false ∧
      (a 7).executable = false ∧ (a 8).executable = false)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (registryCtor : solana_pubkey.Pubkey.new_from_array registryBytes = .ok registryKey)
    (decodedR : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (AspisRefine.PoolHash4.RegistryDelay4 master authority binding rb delay)))
    (decodedE : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 master verifier profile release binding eb)))
    (br : solana_account_info.AccountInfo.try_borrow_data (a 7) = .ok (.Ok (g 7),r 7))
    (rr : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 7) = .ok (Array.to_slice ri))
    (be : solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok (g 8),r 8))
    (re : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 8) = .ok (Array.to_slice ei))
    (findR : solana_pubkey.Pubkey.find_program_address (RegistrySeeds21 master) registryKey = .ok ((a 7).key,rb))
    (findE : solana_pubkey.Pubkey.find_program_address (EntrySeeds21 master profile release) registryKey = .ok ((a 8).key,eb)) :
    AspisX2.registry.authenticate_verifier_selection_v1 (a 0).key (policy3 registryBytes authority binding)
      (Registry18 a) ⟨verifier,profile,release,1#u8⟩ slot =
      .ok (.Ok (AuthSelection21 (policy3 registryBytes authority binding) master verifier profile release slot))
```

## `complete_observed25`

`lean/refine/AspisWithdrawComplete25.lean:21`, module sha256 `dd8dcaa896d14cc64f84c6aa3ee4c1b18ebd7c7a4097e50ad5945ec8953c5837`. Round-22 complete_observed22 with the registry image decoding to the nonzero-delay value.

```lean
theorem complete_observed25
    (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump rb eb : U8) (delay : U64) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (wire : Slice U8) (requestImage : Array U8 320#usize)
    (m : Array U8 384#usize) (c : Array U8 192#usize) (l : Array U8 768#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (base : account_write.AccountCopyV1) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18) (next : Lane12)
    (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize) (slot : U64)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (raw i).key))
    (handles : Function.Injective (fun i => (raw i).data))
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (tokenKey : (raw 15).key = token)
    (registryCtor : solana_pubkey.Pubkey.new_from_array registry = .ok registryKey)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (Accounts22 pool token loader system nativeLoader registryKey raw) i) = .ok (bytes i))
    (nonzero : ∀ b ∈ [registry,authority,binding], NonzeroBytes18 b)
    (requestEq : inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩)
    (masterEq : inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump)
    (checkpointEq : inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump)
    (counter : ∃ headBytes : Array U8 88#usize, ∃ tailBytes : Array U8 672#usize, Array.to_slice l = LaneCounter10 headBytes tailBytes)
    (requestEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request = .ok (.Ok requestImage))
    (tag : wire.val[5]? = some (2#u8))
    (decodedR : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (AspisRefine.PoolHash4.RegistryDelay4 (bytes 0) authority binding rb delay)))
    (decodedE : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb)))
    (against : aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common22 (bytes 0) (bytes 1) (bytes 2) deployment inputs.lane inputs.output_lane result)
        (WithdrawalValue19 (bytes 0) deployment (bytes 13))) result = .ok (.Ok ()))
    (nextOk : pair_forest.next_pair_forest_lane_v1 inputs.lane result = .ok (.Ok next))
    (nextEncoded : pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage))
    (resultEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok resultImage))
    (resultDecoded : aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 (Array.to_slice resultImage) = .ok (.Ok result))
    (prepared : let a := Accounts22 pool token loader system nativeLoader registryKey raw
      ObsPrepare21 pool token loader system nativeLoader a bytes inputs m c l (Page20 (bytes 2) inputs.lane)
        hints digest seed hash base rent (lamports (a 4).lamports) g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧ inputs.hints = hints ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
        .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,
          ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (Plan21 token a hints.vault_authority),none),runtime)) :
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    let images := FullImages22 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
    AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
    Obs22 pool token loader system nativeLoader registryKey a bytes inputs m c l ri ei images profile release rb eb
      hints digest seed hash base rent lamports g r back dispatch verified markerImage →
    Completed22 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
      (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority
```

## `closed_groups25`

`lean/refine/AspisWithdrawCoherentWitness25.lean:19`, module sha256 `fe13976bc9ca9c02d478bc96f9c5b5577ed95cd5a2af7d29fdbaeda2d9c8af4c`. The four Closed22c groups other than the registry image, from the twelve proved POOL-HASH targets.

```lean
theorem closed_groups25 :
    ClosedLoad19 ∧ ClosedMarker21 ∧ ClosedValues22c ∧ WithdrawalWireTagGoal22
```

## `relative_coherent25`

`lean/refine/AspisWithdrawCoherentWitness25.lean:34`, module sha256 `fe13976bc9ca9c02d478bc96f9c5b5577ed95cd5a2af7d29fdbaeda2d9c8af4c`. Round-22 relative_whole_and_consistent22c without the Closed22c hypothesis and with a nonzero-delay registry image.

```lean
theorem relative_coherent25
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb eb : U8) (delay : U64) (hdelay : delay ≠ 0#u64) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (slot : U64)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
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
    inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ ∧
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
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      Obs22 pool token loader system nativeLoader registryKey a bytes inputs m c l ri ei images profile release rb eb
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      Completed22 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
        (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key))
```

## `from_entry_program25`

`lean/refine/AspisWithdrawRegistryV2_25.lean:18`, module sha256 `369f2c52ff21f070185d0adde4c2ca59760ef4dcbe7499563bd96577f5adbde0`. V2 entry selection success gives the registered program equality.

```lean
theorem from_entry_program25 (pool : solana_pubkey.Pubkey) (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1) (entry : EntryValueV2_25) (generation : U64)
    (loader : solana_pubkey.Pubkey) (slot : U64) (authenticated : registry.AuthenticatedVerifierSelectionV1)
    (success : registry.verifier_selection_from_entry_v2 pool policy selection entry generation loader slot =
      .ok (.Ok authenticated)) :
    entry.verifier_program = selection.verifier_program
```

## `decode_of_result_ok25`

`lean/refine/AspisWithdrawRegistryV2_25.lean:31`, module sha256 `369f2c52ff21f070185d0adde4c2ca59760ef4dcbe7499563bd96577f5adbde0`. Result-to-option step under the adopted poolResultOk row.

```lean
theorem decode_of_result_ok25 (resultOk : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    {T E : Type} {source : Result (core.result.Result T E)} {r : core.result.Result T E} {value : T}
    (decoded : source = .ok r) (ok : core.result.Result.ok r = .ok (some value)) :
    source = .ok (.Ok value)
```

## `authenticate_v2_entry25`

`lean/refine/AspisWithdrawRegistryV2_25.lean:43`, module sha256 `369f2c52ff21f070185d0adde4c2ca59760ef4dcbe7499563bd96577f5adbde0`. V2 authentication success gives the decoded V2 entry in account 8 and its program equality.

```lean
theorem authenticate_v2_entry25
    (resultOk : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1) (slot : U64) (authenticated : registry.AuthenticatedVerifierSelectionV1)
    (success : registry.authenticate_verifier_selection_v2 pool policy (Registry18 a) selection slot = .ok (.Ok authenticated)) :
    ∃ (entry : EntryValueV2_25) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2 entryImage = .ok (.Ok entry) ∧
      entry.verifier_program = selection.verifier_program
```

## `RegisteredProgram25`

`lean/refine/AspisWithdrawRegistered25.lean:18`, module sha256 `9049ca984bfc0753be8e01f0ea45f0dd576e69bd9ba682a61ba94a7d3f4b44fa`. Two-branch registered-verifier clause.

```lean
def RegisteredProgram25 (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (a : Fin 17 → solana_account_info.AccountInfo) (program : Array U8 32#usize) : Prop :=
  ((policy.flags &&& 2#u8) = 0#u8 ∧
    ∃ (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      entry.verifier_program = program) ∨
  ((policy.flags &&& 2#u8) ≠ 0#u8 ∧
    ∃ (entry : EntryValueV2_25) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2 entryImage = .ok (.Ok entry) ∧
      entry.verifier_program = program)
```

## `v1_branch_entry25`

`lean/refine/AspisWithdrawRegistered25.lean:46`, module sha256 `9049ca984bfc0753be8e01f0ea45f0dd576e69bd9ba682a61ba94a7d3f4b44fa`. V1 branch: round-24 legacy_registry_entry24 with the mask hypothesis instead of flags = 0.

```lean
theorem v1_branch_entry25 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1) (slot : U64) (authenticated : registry.AuthenticatedVerifierSelectionV1)
    (flag : (policy.flags &&& 2#u8) = 0#u8)
    (success : registry.authenticate_verifier_selection_v1 pool policy (Registry18 a) selection slot = .ok (.Ok authenticated)) :
    ∃ (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      entry.verifier_program = selection.verifier_program
```

## `authenticated_registered25`

`lean/refine/AspisWithdrawRegistered25.lean:74`, module sha256 `9049ca984bfc0753be8e01f0ea45f0dd576e69bd9ba682a61ba94a7d3f4b44fa`. Authentication success gives RegisteredProgram25.

```lean
theorem authenticated_registered25
    (resultOk : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1) (slot : U64) (authenticated : registry.AuthenticatedVerifierSelectionV1)
    (success : registry.authenticate_verifier_selection_v1 pool policy (Registry18 a) selection slot = .ok (.Ok authenticated)) :
    RegisteredProgram25 policy a selection.verifier_program
```

## `dispatch_registered25`

`lean/refine/AspisWithdrawRegistered25.lean:92`, module sha256 `9049ca984bfc0753be8e01f0ea45f0dd576e69bd9ba682a61ba94a7d3f4b44fa`. Dispatch success gives the selected key bytes and RegisteredProgram25.

```lean
theorem dispatch_registered25
    (resultOk : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (slot : U64)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (success : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch)) :
    ∃ program : Array U8 32#usize, solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok program ∧
      RegisteredProgram25 inputs.master.verifier_policy a program
```

## `VerifierConclusion25`

`lean/refine/AspisWithdrawLayer1Statement25.lean:25`, module sha256 `49e13eb68155c56bcdf8037dd0319861f5bb430427d868282458aeaa3f89f89f`. Verifier conclusion with the registered program as a bare key.

```lean
def VerifierConclusion25 (a : Fin 17 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (reported : solana_pubkey.Pubkey)
    (returnedBytes : alloc.vec.Vec U8) (program : Array U8 32#usize) : Prop :=
  dispatch.selected_verifier = (a 9).key ∧
  solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok program ∧
  reported = dispatch.selected_verifier ∧
  account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) =
    .ok (.Ok (some (reported,returnedBytes))) ∧
  (VerifierInstruction18 a dispatch).program_id = dispatch.selected_verifier ∧
  (VerifierInstruction18 a dispatch).data = dispatch.request_bytes ∧
  (VerifierInstruction18 a dispatch).accounts.val =
    [⟨(a 10).key,false,false⟩,⟨(a 0).key,false,false⟩,⟨(a 1).key,false,false⟩,
      ⟨(a 2).key,false,false⟩,⟨(a 7).key,false,false⟩,⟨(a 8).key,false,false⟩,⟨(a 16).key,false,false⟩]
```

## `Layer1Conclusion25`

`lean/refine/AspisWithdrawLayer1Statement25.lean:39`, module sha256 `49e13eb68155c56bcdf8037dd0319861f5bb430427d868282458aeaa3f89f89f`. Layer 1 conclusion with the two-branch registered-verifier clause.

```lean
def Layer1Conclusion25 (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) (root : Execution21) (depth : Usize) : Prop :=
  LocalPhysical10 pool token (a 12).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (masterBytes : Array U8 32#usize),
    SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
    inputs.request.public = .Withdrawal pub ∧
    plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
    plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧
    plan.amount.val = pub.amount.val ∧ 0 < plan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 12).key (a 13).key plan.amount.val) ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
    ∃ (reported : solana_pubkey.Pubkey) (returnedBytes : alloc.vec.Vec U8) (program : Array U8 32#usize),
      RegisteredProgram25 inputs.master.verifier_policy a program ∧
      VerifierConclusion25 a dispatch reported returnedBytes program ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok verified.authenticated.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 returnedBytes.deref =
        .ok (.Ok verified.authenticated.value)
```

## `Statement25`

`lean/refine/AspisWithdrawLayer1Statement25.lean:72`, module sha256 `49e13eb68155c56bcdf8037dd0319861f5bb430427d868282458aeaa3f89f89f`. Statement24 without LegacyRegistryMode24.

```lean
def Statement25 : Prop :=
  AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24 →
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n →
  Layer1Conclusion25 pool token a data slot rent runtime runtimeOut root depth
```

## `withdraw_layer1_25`

`lean/refine/AspisWithdrawLayer1Statement25.lean:82`, module sha256 `49e13eb68155c56bcdf8037dd0319861f5bb430427d868282458aeaa3f89f89f`. Proof of Statement25.

```lean
theorem withdraw_layer1_25 : Statement25
```

## `statement25_to18`

`lean/refine/AspisWithdrawLayer2Plug25.lean:22`, module sha256 `bf5333bfc6f1cdf29c19cc670503b841f382139ec65fba1d039a67846f9f66c2`. Statement25 projects to Statement18.

```lean
theorem statement25_to18 (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) : Statement18
```

## `withdraw_layer2_with_debit25`

`lean/refine/AspisWithdrawLayer2Plug25.lean:32`, module sha256 `bf5333bfc6f1cdf29c19cc670503b841f382139ec65fba1d039a67846f9f66c2`. Layer 2 consequence through Statement25.

```lean
theorem withdraw_layer2_with_debit25 (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1) :
    PhysicalTransaction pool token (a 12).key t rss ∧
    SolvencyConclusion4 pool token (a 12).key [rss] t.1.before t.1.after ∧
    ∃ amount : Nat, 0 < amount ∧ debits16 pool token (a 12).key rss.flatten = amount
```

## `Completed25`

`lean/refine/AspisWithdrawJointWitness25.lean:23`, module sha256 `e1faabb6888068c5a6429d5561642be6ea4813ea3c9a1dac132dc3ffa3b28936`. Completed24 without the legacy-mode conjunct.

```lean
def Completed25 (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (images : Fin 17 → Slice U8) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (base : account_write.AccountCopyV1) (bytes : Fin 18 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (entry : EntryValue21) (entryImage : Array U8 192#usize)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (bump : U8) : Prop :=
  Completed22 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified entry entryImage g r bump ∧
  let plan := Plan21 token a bump
  let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
  let append := PageAppend12 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
  let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
  Layer1Conclusion25 pool token a wire slot rent runtime runtime root 1#usize
```

## `relative_whole_and_consistent25`

`lean/refine/AspisWithdrawJointWitness25.lean:40`, module sha256 `e1faabb6888068c5a6429d5561642be6ea4813ea3c9a1dac132dc3ffa3b28936`. Joint witness: no Closed22c premise, nonzero delay, no legacy-mode restriction.

```lean
theorem relative_whole_and_consistent25
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb eb : U8) (delay : U64) (hdelay : delay ≠ 0#u64) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (slot : U64)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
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
    inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ ∧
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
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      Obs22 pool token loader system nativeLoader registryKey a bytes inputs m c l ri ei images profile release rb eb
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      Completed25 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
        (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key))
```

## `registered_of_legacy25`

`lean/refine/AspisWithdrawAudit25.lean:12`, module sha256 `9f83c106edca90e2e40b168ec77c5939a575df154d29468a141568685b6b60c8`. Round-24 clause is the first disjunct.

```lean
theorem registered_of_legacy25 (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (a : Fin 17 → solana_account_info.AccountInfo) (program : Array U8 32#usize)
    (flag : policy.flags = 0#u8) (h : RegisteredProgram25 policy a program) :
    ∃ (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      entry.verifier_program = program
```
